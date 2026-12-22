import Curvature.Optical.Massive.Data.Slices

/-!
# Real tensor heat norms on a small family

Take the actual tensor heat operator on each strongly measurable
family of full real lists. Its output is read with Lebesgue measure
in the bulk and area measure in the literal time supremum. Fourier
and spectral blocks share the same cutoff.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Family

open Sharp (X Cutoff)
open Sharp.Frame (Leaf ListSpace Slab)
open Heat (Profiles)
open Heat.Parameter (Time completed Lists)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice_zero)

variable {s C₀ h η : ℝ} (F : Family C₀ h η s)

abbrev leaf (t : Time s) := (F.slice t).leaf

theorem joint : Sharp.Bands.Joint F.leaf := by
  let j := fun z : Time s × X => (z.1.val,z.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm (z : Time s × X) : j z ∈ Icc 0 s ×ˢ (univ : Set X) := ⟨z.1.property,trivial⟩
  have hg (t : Time s) : (F.leaf t).P.g = fun x => F.g (t.val,x) := funext fun x => (F.g_eq t x).symm
  have he (t : Time s) : (F.leaf t).e = F.e t := (F.e_eq t).symm
  constructor
  · simp only [hg]
    exact F.metric.continuousOn.comp_continuous hj hm
  · simp only [hg]
    exact (Slab.spatial (f := fun t x => F.g (t,x)) F.time.1
      F.metric).continuousOn.comp_continuous hj hm
  · intro i
    simp only [he]
    exact (F.smooth i).continuousOn.comp_continuous hj hm
  · intro i
    simp only [he]
    exact (Slab.spatial (f := fun t x => F.e t x i) F.time.1
      (F.smooth i)).continuousOn.comp_continuous hj hm

variable {r : ℕ} (p : Profiles) {q : Mode} {f : Time s × X → ListSpace r}
    {u : Time s → Lists r}

def pivot (u : Time s → Lists r) (t : Time s) : (F.leaf t).Pivot r :=
  ((F.leaf t).read r).symm (u t)

def areaBlock (u : Time s → Lists r) (j : ℕ) (t : Time s) : (F.leaf t).Pivot r :=
  Sharp.Bands.heat (F.leaf t) p j (F.pivot u t)

def block (u : Time s → Lists r) (j : ℕ) (t : Time s) : Lists r :=
  (F.leaf t).read r (F.areaBlock p u j t)

theorem block_eq (u : Time s → Lists r) (j : ℕ) (t : Time s) :
    F.block p u j t = Heat.Parameter.op (F.leaf t) r (p.h j) (u t) := rfl

theorem block_zero (u : Time s → Lists r) (t : Time s) :
    F.block p u 0 t = Heat.Parameter.op (F.leaf t) r (Heat.Profile.symbol p.n (-1)) (u t) := rfl

theorem block_succ (u : Time s → Lists r) (j : ℕ) (t : Time s) :
    F.block p u (j+1) t =
      Heat.Parameter.op (F.leaf t) r (Heat.Profile.symbol (Heat.Profile.band p.n) j) (u t) := rfl

theorem block_ae (u : Time s → Lists r) (j : ℕ) (t : Time s) :
    ⇑(F.block p u j t) =ᵐ[volume] F.areaBlock p u j t :=
  (F.leaf t).read_ae _ _

theorem block_measurable (hu : Admissible q f u) (j : ℕ) :
    StronglyMeasurable[completed s] (F.block p u j) ∧
    Measurable[completed s,_] (fun t => ‖F.areaBlock p u j t‖ₑ) := by
  obtain ⟨h₁,h₂⟩ := (Sharp.Bands.prescribed F.time F.joint
    Heat.Bands.Cutoff.standard j (p.h j) hu.stronglyMeasurable).2
  exact ⟨h₁,by simp only [← ofReal_norm]; exact h₂.ennreal_ofReal⟩

theorem prescribed (C : Cutoff) (hu : Admissible q f u) (j : ℕ) :
    Measurable[completed s,_] (fun t => ‖F.areaBlock p u j t‖ₑ) ∧
    Measurable[completed s,_] (fun t => ‖Sharp.Bands.spectral (F.leaf t) C j (F.pivot u t)‖ₑ) ∧
    Measurable[completed s,_] (fun t => ‖Sharp.realProject C j (u t)‖ₑ) := by
  have he (t : Time s) : (F.leaf t).read r (F.pivot u t) = u t :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hh := Sharp.Bands.measurable_masses F.time F.joint C p (u := F.pivot u)
    (by simp only [he]; exact hu.stronglyMeasurable) j
  simpa only [Sharp.Bands.a,Sharp.Bands.b,Sharp.Bands.d,Sharp.Bands.fourier,he,areaBlock] using hh

def Yq (q : Mode) (u : Time s → Lists r) : ℝ≥0∞ :=
  match q with
  | .two => Z .two fun j t => ‖F.block p u j t‖ₑ
  | .sup => Z .sup fun j t => ‖F.areaBlock p u j t‖ₑ

theorem Yq_two (u : Time s → Lists r) :
    F.Yq p .two u = ∑' j, eLpNorm (F.block p u j) 2 (intervalMeasure s) :=
  tsum_congr fun j => eLpNorm_enorm (F.block p u j)

theorem Yq_sup (u : Time s → Lists r) :
    F.Yq p .sup u = ∑' j, ⨆ t, ‖F.areaBlock p u j t‖ₑ := rfl

theorem Yq_congr {v : Time s → Lists r} (huv : u =ᵐ[intervalMeasure s] v) :
    F.Yq p .two u = F.Yq p .two v := by
  rw [Yq_two,Yq_two]
  refine tsum_congr fun j => eLpNorm_congr_ae (huv.mono fun t ht => ?_)
  rw [F.block_eq,F.block_eq,ht]

open scoped Classical in
def Y (q : Mode) (f : Time s × X → ListSpace r) :=
  if Admissible q f (Fourier.ProductL2.slice volume f) then
    F.Yq p q (Fourier.ProductL2.slice volume f) else ⊤

theorem Y_eq (hu : Admissible q f u) : F.Y p q f = F.Yq p q u := by
  rw [Y,if_pos hu.canonical]
  cases q with
  | two => exact F.Yq_congr p (hu.version EventuallyEq.rfl).symm
  | sup => rw [funext hu.slice_eq]

theorem Y_admissible (hf : F.Y p q f ≠ ⊤) :
    Admissible q f (Fourier.ProductL2.slice volume f) := by
  by_contra hc
  exact hf (if_neg hc)

theorem Y_borel (hu : Admissible .two f u) :
    ∃ G : Time s × X → ListSpace r, StronglyMeasurable G ∧
      f =ᵐ[(intervalMeasure s).prod volume] G ∧
      (∀ t, ¬ MemLp (fun x => G (t,x)) 2 (F.slice t).area →
        Fourier.ProductL2.slice volume G t = 0) ∧
      F.Y p .two f = F.Yq p .two (Fourier.ProductL2.slice volume G) := by
  obtain ⟨G,hG,he,he'⟩ := hu.borel
  exact ⟨G,hG,he,fun t ht => slice_zero (mt (F.leaf t).P.memLp_iff.mpr ht),
    (F.Y_eq p hu).trans (F.Yq_congr p he')⟩

end Curvature.Optical.Massive.Family
