import Curvature.Strategy.Framed.Maximal.Restriction
import Curvature.Strategy.NormalGraph.Prefix
import Curvature.Strategy.Provisional.Inputs

/-!
# Uniform normal geometry of a prefix

Definition `st:fd152-2:normal-data` and Lemma `st:fd152-2:maximal-slab`. A comparison
`Λ⁻¹I ≤ g ≤ ΛI` in the normal coordinates turns prefix inputs into a uniform normal product, and
its restriction to the whole interval is a framed maximal slab with flow `(0,x) ↦ (t,x)`. The
record of the definition adds the bounds of the metric gradient in `L^∞_t L³(dx)` and of the
defect `1 - n` in the energy space. It is stated for any distortion parameter.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space)
open Bel (ChartPoint ChartSpace)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (metricArray prefixConstant one_le_prefixConstant)
open Optical
open Optical.Lapse (Framed UniformProduct slab)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Parabolic (spatialDeriv)
open Sobolev (axis classicalGradient)
open Temporal (Leaf inclusion)
open TimeCut (Cut restricted)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] ReferenceCut.leafCharts ReferenceCut.leafManifold

variable {S r Λ Λ' : ℝ}

/-- The spatial differential of a function which is smooth up to the caps is continuous. -/
theorem spatial_continuous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hS : 0 < S) {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 S ×ˢ univ)) :
    ContinuousOn (spatialDeriv f) (Icc 0 S ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (Icc 0 S ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ
  have he : EqOn (spatialDeriv f) (fun z => (fderivWithin ℝ f (Icc 0 S ×ˢ univ) z).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) (Icc 0 S ×ˢ univ) := by
    intro z hz
    have h := ((hf.differentiableOn (by simp)) z hz).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun x : E => (z.1,x)) (ContinuousLinearMap.inr ℝ ℝ E) univ z.2 :=
      (hasFDerivAt_prodMk_right z.1 z.2).hasFDerivWithinAt
    have hm : MapsTo (fun x : E => (z.1,x)) univ (Icc 0 S ×ˢ univ) := fun x _ => ⟨hz.1,mem_univ x⟩
    have h' := HasFDerivWithinAt.comp (g := f) z.2 h hg hm
    exact (hasFDerivWithinAt_univ.mp h').fderiv
  refine ContinuousOn.congr ?_ he
  exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip (.inr ℝ ℝ E)).continuous.comp_continuousOn
    (hf.continuousOn_fderivWithin hu (by simp))

section Comparison
variable {B : Framed S}

variable (B) in
/-- The comparison `Λ⁻¹I ≤ g ≤ ΛI` on the slab, in the normal coordinates. -/
def Compared (Λ : ℝ) : Prop :=
  ∀ y ∈ slab S, ∀ v : ChartSpace, Λ⁻¹ * ‖v‖^2 ≤ B.g y v v ∧ B.g y v v ≤ Λ * ‖v‖^2

/-- The constant of a comparison is at least one. -/
theorem Compared.one_le (h : Compared B Λ) : 1 ≤ Λ := by
  have hy : ((0,0) : ChartPoint) ∈ slab S := ⟨left_mem_Icc.mpr B.length.le,mem_univ _⟩
  let v : ChartSpace := axis 0
  have hv : ‖v‖ = 1 := by simp [v,axis]
  have hp : 0 < B.g (0,0) v v :=
    B.positive hy v (norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero))
  obtain ⟨h₁,h₂⟩ := h _ hy v
  rw [hv,one_pow,mul_one] at h₁ h₂
  have h₀ : 0 < Λ := hp.trans_le h₂
  by_contra hn
  exact absurd (h₁.trans h₂) (not_le.mpr ((not_le.mp hn).trans (one_lt_inv₀ h₀ |>.mpr
    (not_le.mp hn))))

theorem Compared.mono (h : Compared B Λ) (hΛ : Λ ≤ Λ') : Compared B Λ' := by
  have h₀ : 0 < Λ := zero_lt_one.trans_le h.one_le
  exact fun y hy v => ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ h₀ hΛ) (sq_nonneg _)).trans
    (h y hy v).1,(h y hy v).2.trans (mul_le_mul_of_nonneg_right hΛ (sq_nonneg _))⟩

theorem Compared.cut (h : Compared B Λ) (hr : r ∈ Ioc 0 S) : Compared (cut B hr) Λ :=
  fun y hy => h y (slab_subset hr.2 hy)

/-- The length of the metric gradient is continuous up to the caps. -/
theorem metricGradient_continuous (B : Framed S) :
    ContinuousOn (fun z : ChartPoint => ‖classicalGradient (metricArray B z.1) z.2‖)
      (Icc 0 S ×ˢ univ) := by
  have hs : ContDiffOn ℝ ∞ (fun z : ChartPoint => metricArray B z.1 z.2) (Icc 0 S ×ˢ univ) :=
    NormalGraph.cartesian.contDiff.comp_contDiffOn (Lapse.Framed.regular B.smooth_g)
  have hd := spatial_continuous B.length hs
  exact ((PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i =>
    hd.clm_apply (continuousOn_const (c := axis i)))).norm

/-- The size of the metric gradient in `L^∞_t L³(dx)` is attained by the supremum over all
closed slices. -/
theorem metricGradient_sup (B : Framed S) :
    ⨆ t ∈ Icc 0 S, eLpNorm (classicalGradient (metricArray B t)) 3 volume =
      essSup (fun t => eLpNorm (classicalGradient (metricArray B t)) 3 volume)
        (volume.restrict (Icc 0 S)) := by
  have h := (SliceBounds.slice_bounds_on (J := fun _ => 1) (p := 3) B.length continuousOn_const
    (metricGradient_continuous B) (by norm_num)).2
  have he (t : ℝ) : SliceBounds.size (fun _ => 1)
      (fun z : ChartPoint => ‖classicalGradient (metricArray B z.1) z.2‖) 3 t =
        eLpNorm (classicalGradient (metricArray B t)) 3 volume := by
    rw [SliceBounds.size]
    simp only [ENNReal.ofReal_one,withDensity_const,one_smul]
    rw [show ENNReal.ofReal 3 = 3 by norm_num]
    exact eLpNorm_norm _
  rw [funext he] at h
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact h

end Comparison

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d d₀ d₁ e : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

namespace Inputs
variable (I : Inputs P D hs S d z)

/-- Prefix inputs with a comparison of the metric are a uniform normal product. -/
def uniform (hc : Compared I.toFramed Λ) : UniformProduct S Λ where
  toFramed := I.toFramed
  time := I.time
  one := hc.one_le
  lapse _ hy := I.lapse_mem hy
  comparison := hc
  limit := I.limit
  vacuum := I.vacuum
  maximal := I.maximal

/-- **Lemma** `st:fd152-2:maximal-slab`. The product of prefix inputs with `Λ⁻¹I ≤ g ≤ ΛI` is a
framed maximal slab over the clock interval `[0,S]`. -/
def framed_slab (hc : Compared I.toFramed Λ) :=
  (I.uniform hc).framed_slab I.length Subset.rfl

/-- The normal flow of the framed slab from the initial leaf is `(0,x) ↦ (t,x)`. -/
theorem framed_flow (hc : Compared I.toFramed Λ) :
    let B := I.uniform hc
    let K := Time.Domain.closedInterval I.length
    let C := B.cutting I.length Subset.rfl
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock B.times) (K := K) (J := B.times) Subset.rfl
    letI := TimeCut.leafManifold (t := cutClock B.times) (K := K) (J := B.times) Subset.rfl
    let c : K := ⟨0,le_rfl,I.length.le⟩
    ∀ τ : K, ∀ p : Leaf K (restricted (cutClock B.times) K) c,
      ((I.framed_slab hc).slab.product c (τ,p)).val = (⟨τ.val,τ.property⟩,p.val.val.2) :=
  ((I.uniform hc).temporal_product I.length Subset.rfl).2.2

end Inputs

/-- **Definition** `st:fd152-2:normal-data`. The normal geometry record of prefix inputs for the
distortion parameter `d₀`, with comparison constant `Λ = 2e^{2d₀}`. The framed maximal slab is a
consequence of the comparison, see `NormalRecord.framed_slab`. -/
structure NormalRecord (I : Inputs P D hs S d z) (d₀ : ℝ) : Prop where
  comparison : Compared I.toFramed (prefixConstant d₀)
  gradient : essSup (fun t => eLpNorm (classicalGradient (metricArray I.toFramed t)) 3 volume)
    (volume.restrict (Icc 0 S)) < ⊤
  path : I.toFramed.EnergyPath

namespace NormalRecord
variable {I : Inputs P D hs S d z}

/-- The two estimates which are not part of the inputs give the record. -/
theorem of_bounds (hc : Compared I.toFramed (prefixConstant d₀))
    (hg : ⨆ t ∈ Icc 0 S, eLpNorm (classicalGradient (metricArray I.toFramed t)) 3 volume < ⊤) :
    NormalRecord I d₀ where
  comparison := hc
  gradient := (metricGradient_sup I.toFramed).symm.trans_lt hg
  path := I.lapse_path.energy

variable (N : NormalRecord I d₀)
include N

/-- The metric gradient is bounded in `L³(dx)` on all closed slices. -/
theorem gradient_bounded :
    ⨆ t ∈ Icc 0 S, eLpNorm (classicalGradient (metricArray I.toFramed t)) 3 volume < ⊤ :=
  (metricGradient_sup I.toFramed).trans_lt N.gradient

/-- The framed maximal slab of the record. -/
def framed_slab := I.framed_slab N.comparison

theorem mono (h : d₀ ≤ d₁) : NormalRecord I d₁ where
  comparison := N.comparison.mono (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h zero_le_two)) zero_le_two)
  gradient := N.gradient
  path := N.path

theorem weaken (h : d ≤ e) : NormalRecord (I.weaken h) d₀ := ⟨N.comparison,N.gradient,N.path⟩

/-- The record on a shorter positive prefix. -/
theorem restrict (hr : r ∈ Ioc 0 S) : NormalRecord (I.restrict hr) d₀ :=
  of_bounds (N.comparison.cut hr) (lt_of_le_of_lt (biSup_mono fun _ ht =>
    Icc_subset_Icc_right hr.2 ht) N.gradient_bounded)

end NormalRecord
end Curvature.Strategy.Provisional
