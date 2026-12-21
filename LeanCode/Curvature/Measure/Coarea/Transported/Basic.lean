import Curvature.Measure.Coarea.SpacetimeChart

/-!
# Transported charts on one hypersurface and on an open foliation

Definition 30.22 (st:coarea:transported). The time derivative of each
parametrization is fixed by the optical generator. The target of the
one-level chart is an open subset of the full level subtype, contained
in its interior.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

local notation "S" => 𝓘(ℝ,V)
variable [IsManifold I ∞ M]

local notation "R" => (𝓡∂ 3)
local notation "B" => 𝓘(ℝ,ℝ × Plane)
local notation "F" => 𝓘(ℝ,ℝ × (ℝ × Plane))


structure TransportedChart (s : ℝ) (J' : Set ℝ) (W : Set Plane)
    extends PartialEquiv (ℝ × Plane) (Sheet u s) where
  optical : h.Optical
  interval : J'.OrdConnected
  open_time : IsOpen J'
  subset : J' ⊆ J.carrier
  open_space : IsOpen W
  source_eq : source = J' ×ˢ W
  target_open : IsOpen target
  interior : ∀ q ∈ target, I.IsInteriorPoint q.val
  smooth : letI := (h.atlas s).charted
    ContMDiffOn B R ∞ toFun source
  smooth_inv : letI := (h.atlas s).charted
    ContMDiffOn R B ∞ invFun target
  time : ∀ z ∈ source, t (toFun z).val = z.1
  velocity : ∀ z ∈ source,
    mfderiv B I (Subtype.val ∘ toFun) z (1,0) =
      h.n (toFun z).val • h.L (toFun z).val

structure TransportedFoliation (J' : Set ℝ) (W : Set (ℝ × Plane))
    extends PartialEquiv (ℝ × (ℝ × Plane)) M where
  optical : h.Optical
  interval : J'.OrdConnected
  open_time : IsOpen J'
  subset : J' ⊆ J.carrier
  open_space : IsOpen W
  source_eq : source = J' ×ˢ W
  target_open : IsOpen target
  interior : ∀ p ∈ target, I.IsInteriorPoint p
  smooth : ContMDiffOn F I ∞ toFun source
  smooth_inv : ContMDiffOn I F ∞ invFun target
  time : ∀ z ∈ source, t (toFun z) = z.1
  label : ∀ z ∈ source, u (toFun z) = z.2.1
  velocity : ∀ z ∈ source, mfderiv F I toFun z (1,0) = h.n (toFun z) • h.L (toFun z)

namespace TransportedChart

variable {h} {s : ℝ} {J' : Set ℝ} {W : Set Plane} (X : TransportedChart h s J' W)
    {z : ℝ × Plane}

theorem source_open : IsOpen X.source := X.source_eq.symm ▸ X.open_time.prod X.open_space

def map : ℝ × Plane → M := Subtype.val ∘ X.toFun

theorem map_smooth : ContMDiffOn B I ∞ X.map X.source := by
  letI := (h.atlas s).charted
  exact (h.atlas s).inclusion.comp_contMDiffOn X.smooth

theorem map_label (z : ℝ × Plane) : u (X.map z) = s := (X.toFun z).property

theorem map_time (hz : z ∈ X.source) : t (X.map z) = z.1 := X.time _ hz

theorem time_derivative (hz : z ∈ X.source) (v : ℝ × Plane) :
    mvfderiv I t (X.map z) (mfderiv B I X.map z v) = v.1 := by
  let L := ContinuousLinearMap.fst ℝ ℝ Plane
  have he : t ∘ X.map =ᶠ[𝓝 z] L := (X.source_open.eventually_mem hz).mono
    fun _ hw => X.map_time hw
  have hm := (X.map_smooth.contMDiffAt (X.source_open.mem_nhds hz)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z (h.clock.mdifferentiable one_ne_zero (X.map z)) hm
  rw [mfderiv_eq_fderiv, he.fderiv_eq, L.fderiv] at hc
  exact (DFunLike.congr_fun hc v).symm

theorem label_derivative (hz : z ∈ X.source) (v : ℝ × Plane) :
    mvfderiv I u (X.map z) (mfderiv B I X.map z v) = 0 := by
  have hm := (X.map_smooth.contMDiffAt (X.source_open.mem_nhds hz)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z (h.smooth_u.mdifferentiable _) hm
  rw [show (u ∘ X.map) = fun _ => s from funext X.map_label, mfderiv_const] at hc
  exact (DFunLike.congr_fun hc v).symm

theorem map_injective (hz : z ∈ X.source) : Function.Injective (mfderiv B I X.map z) := by
  letI := (h.atlas s).charted
  letI := (h.atlas s).manifold
  have hf := (X.smooth.contMDiffAt (X.source_open.mem_nhds hz)).mdifferentiableAt (by simp)
  have hg := (X.smooth_inv.contMDiffAt
    (X.target_open.mem_nhds (X.map_source' hz))).mdifferentiableAt (by simp)
  have he : X.invFun ∘ X.toFun =ᶠ[𝓝 z] id :=
    (X.source_open.eventually_mem hz).mono X.left_inv'
  have H := he.mfderiv_eq (I := B) (I' := B)
  rw [mfderiv_comp _ hg hf, mfderiv_id] at H
  rw [map, mfderiv_comp _ ((h.atlas s).inclusion.mdifferentiable (by simp) _) hf]
  apply ((h.atlas s).immersion _).comp
  exact Function.LeftInverse.injective (f := mfderiv B R X.toFun z)
    (g := mfderiv R B X.invFun (X.toFun z)) fun v => DFunLike.congr_fun H v

end TransportedChart
end Curvature.Coarea
