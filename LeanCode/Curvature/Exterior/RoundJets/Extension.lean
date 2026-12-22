import Curvature.Exterior.RoundJets.Metric
import Curvature.Initial.Cap.Outer.Calculus
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Comparing angular coordinates with a radial extension

For `st:fd094-2:round-jets`, use the degree-zero extension from the
initial round calculus. On a given chart this is composition with
radial projection followed by deletion of one coordinate. Translate
the spatial base point to zero before estimating the inside map, so
the bounds are independent of the spatial domain.
-/

open Filter Metric Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Exterior.RoundJets

open Angular (Sphere Space ChartPlane)
open Initial.Cap.Outer (Pair Ω lift omegaVec smooth_omega)
open Initial.Coercivity (radial radial_smooth radial_unit)
open Initial.Local.Rotation (project)
open Optical.JetProducts (jet)

abbrev W := WithLp 2 (Space × ChartPlane)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space × Sphere → E} {z : ChartPlane} {Y : Space} {p : Sphere} {c : Index}

def pullback (c : Index) (F : Space × Sphere → E) (w : W) := F (w.fst,omega c w.snd)

theorem pullback_smooth {w : W} (hz : w.snd ∈ U)
    (hf : ContMDiffAt ((𝓘(ℝ,Space)).prod (𝓡 2)) 𝓘(ℝ,E) ∞ F (w.fst,omega c w.snd)) :
    ContDiffAt ℝ ∞ (pullback c F) w := by
  have ha := (omega_smooth c).contMDiffAt (isOpen_ball.mem_nhds (inside hz))
  exact (hf.comp w ((WithLp.fstL 2 ℝ Space ChartPlane).contDiff.contMDiff.contMDiffAt.prodMk
    (ha.comp w (WithLp.sndL 2 ℝ Space ChartPlane).contDiff.contMDiff.contMDiffAt))).contDiffAt

def toChart (c : Index) (x : Pair) : W := WithLp.toLp 2 (x.1,project c (omegaVec x))

theorem toChart_smooth (c : Index) : ContDiffOn ℝ ∞ (toChart c) Ω :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Space ChartPlane).symm.contDiff.comp_contDiffOn
    (contDiffOn_fst.prodMk ((Initial.Local.Rotation.project_smooth c).comp_contDiffOn smooth_omega))

theorem toChart_at (Y : Space) (hz : z ∈ U) :
    toChart c (Y,(omega c z).val) = WithLp.toLp 2 (Y,z) := by
  rw [toChart,omegaVec,radial_unit,omega_val c (inside hz),position,Initial.Local.Rotation.right]

theorem toChart_jets (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i : Index, ∀ q : Sphere, jet m (toChart i) (0,q.val) ≤ B := by
  have hk : IsCompact (({0} : Set Space) ×ˢ Sphere) :=
    isCompact_singleton.prod (isCompact_sphere _ _)
  have ho : ({0} : Set Space) ×ˢ Sphere ⊆ Ω :=
    fun x hx => ne_zero_of_mem_unit_sphere (⟨x.2,hx.2⟩ : Sphere)
  choose B hB hb using fun i => Optical.JetProducts.compact
    Initial.Cap.Outer.opened hk ho (toChart_smooth i) m
  have h (i : Index) : B i ≤ ∑ j, B j :=
    Finset.single_le_sum (f := B) (fun j _ => zero_le_one.trans (hB j)) (Finset.mem_univ _)
  exact ⟨_,(hB (0,true)).trans (h _),fun i q =>
    (hb i (0,q.val) ⟨rfl,q.property⟩).trans (h i)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem lift_eq (F : Space × Sphere → E) (Y : Space) (hz : z ∈ U) (c : Index) :
    lift F =ᶠ[𝓝 (Y,(omega c z).val)] pullback c F ∘ toChart c := by
  have hs : ContinuousAt (fun x : Pair => radial x.2) (Y,(omega c z).val) :=
    (show ContinuousAt radial (Prod.snd (Y,(omega c z).val)) from
      (radial_smooth (omega c z)).continuousAt).comp continuousAt_snd
  have hp : radial (omega c z).val ∈ Initial.Local.Rotation.patch 0 c := by
    rw [radial_unit]
    exact omega_mem c (inside hz)
  filter_upwards [hs.eventually ((Initial.Local.Rotation.open_patch 0 c).eventually_mem hp)]
    with x hx
  change F (x.1,radial x.2) = F (x.1,omega c (project c (radial x.2).val))
  rw [omega_project c hx]

theorem translate_jet {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (m : ℕ) (g : D → E) (a x : D) : jet m (fun u => g (a + u)) x = jet m g (a+x) := by
  simp only [jet,iteratedFDeriv_comp_add_left]

theorem lift_bound (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {f : Space × Sphere → V} {i : Index} {w : W},
      w.snd ∈ U → ContDiffAt ℝ ∞ (pullback i f) w →
      jet m (lift f) (w.fst,(omega i w.snd).val) ≤ K * jet m (pullback i f) w := by
  obtain ⟨B,hB,hb⟩ := toChart_jets m
  refine ⟨Optical.JetProducts.C m * B^m,one_le_mul_of_one_le_of_one_le
    (Optical.JetProducts.one_le _) (one_le_pow₀ hB),?_⟩
  intro V _ _ f i w hz hf
  let a : W := WithLp.toLp 2 (w.fst,0)
  let b : Pair := (w.fst,0)
  let q := omega i w.snd
  let x : Pair := (0,q.val)
  have ha : a + toChart i x = w := by
    rw [show x = (0,(omega i w.snd).val) from rfl,toChart_at 0 hz]
    exact WithLp.ofLp_injective 2 (Prod.ext (add_zero _) (zero_add _))
  have hs : ContDiffAt ℝ ∞ (fun t => pullback i f (a + t)) (toChart i x) :=
    (show ContDiffAt ℝ ∞ (pullback i f) (a + toChart i x) by rwa [ha]).comp _
      (contDiffAt_const.add contDiffAt_id)
  have ht := (toChart_smooth i).contDiffAt
    (Initial.Cap.Outer.opened.mem_nhds (Initial.Cap.Outer.mem 0 q))
  have hd := Optical.JetProducts.composition hs ht hB (hb i q) (le_refl _)
  have he : (fun t => (pullback i f ∘ toChart i) (b + t)) =
      (fun t => pullback i f (a + t)) ∘ toChart i := by
    funext t
    apply congrArg (pullback i f)
    exact WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [toChart,b,a,omegaVec]))
  rw [← he,translate_jet,translate_jet,ha] at hd
  rw [Optical.JetProducts.congr (lift_eq f w.fst hz i)]
  simpa only [b,q,x,Prod.mk_add_mk,zero_add,add_zero] using hd

end Curvature.Exterior.RoundJets
