import Curvature.Connection.Temporal.Background
import Curvature.Elliptic.ScalarChart.Compact
import Curvature.LowReference.RealForms
import Curvature.Optical.Lapse.FixedExterior.Background
import Curvature.Recovery.Lengths

/-!
# Background of the low reference window

`st:low-reference:time-window:background`. The items which are not direct uses of earlier modules:
the integrability criterion, the pairing of square integrable arrays, continuous maps from closed
intervals, compact images, the cutoff of the unit ball with its rescalings, and the volume of balls.
The real forms of item (2) are in `Curvature.LowReference.RealForms`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology InnerProductSpace

noncomputable section

namespace Curvature.LowReference.Background

open Weighted (X)

section Integrals

variable {Z E : Type*} [MeasurableSpace Z] {μ : Measure Z} [NormedAddCommGroup E]

/-- Item (3): Bochner integrability is strong measurability with finite integral of the norm. -/
theorem integrable_iff {f : Z → E} : Integrable f μ ↔
    AEStronglyMeasurable f μ ∧ ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ < ⊤ :=
  and_congr_right fun _ => hasFiniteIntegral_iff_norm f

/-- Item (4): the pairing of two arrays with integrable squared lengths. -/
theorem pairing (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] {v w : Z → E}
    (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ)
    (hv₂ : Integrable (fun x => ‖v x‖ ^ 2) μ) (hw₂ : Integrable (fun x => ‖w x‖ ^ 2) μ) :
    (∀ x, ‖⟪v x,w x⟫_𝕜‖ ≤ ‖v x‖ * ‖w x‖) ∧ AEStronglyMeasurable (fun x => ⟪v x,w x⟫_𝕜) μ ∧
    Integrable (fun x => ‖v x‖ * ‖w x‖) μ ∧ Integrable (fun x => ⟪v x,w x⟫_𝕜) μ ∧
    ∫⁻ x, ‖⟪v x,w x⟫_𝕜‖ₑ ∂μ ≤ eLpNorm v 2 μ * eLpNorm w 2 μ := by
  have hb (x : Z) : ‖⟪v x,w x⟫_𝕜‖ ≤ ‖v x‖ * ‖w x‖ := norm_inner_le_norm _ _
  have hm : AEStronglyMeasurable (fun x => ⟪v x,w x⟫_𝕜) μ := hv.inner hw
  obtain ⟨hi,hn,-⟩ := Recovery.length_product (r := 1) (p := 2) (q := 2)
    (by rw [ENNReal.inv_two_add_inv_two,inv_one])
    ((memLp_two_iff_integrable_sq_norm hv).mpr hv₂) ((memLp_two_iff_integrable_sq_norm hw).mpr hw₂)
  have hp := memLp_one_iff_integrable.mp hi
  refine ⟨hb,hm,hp,hp.mono' hm (.of_forall hb),?_⟩
  rw [← eLpNorm_one_eq_lintegral_enorm]
  refine (eLpNorm_mono_ae (.of_forall fun x => ?_)).trans hn
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact hb x

end Integrals

section Compact

variable {Z Y : Type*} [TopologicalSpace Z] [NormedAddCommGroup Y]

/-- Item (10): the image of a compact set under a continuous map is compact and bounded. -/
theorem compact_image {K : Set Z} (hK : IsCompact K) {f : Z → Y} (hf : ContinuousOn f K) :
    IsCompact (f '' K) ∧ Bornology.IsBounded (f '' K) ∧ ∃ C, ∀ x ∈ K, ‖f x‖ ≤ C := by
  have h := hK.image_of_continuousOn hf
  obtain ⟨C,hC⟩ := h.isBounded.exists_norm_le
  exact ⟨h,h.isBounded,C,fun x hx => hC _ (mem_image_of_mem f hx)⟩

/-- Item (7): a continuous map from a closed interval, which may be a point or empty, is strongly
measurable with compact and bounded image. -/
theorem interval_path {a b : ℝ} {f : Icc a b → Y} (hf : Continuous f) :
    StronglyMeasurable f ∧ IsCompact (range f) ∧ Bornology.IsBounded (range f) ∧
      ∃ C, ∀ t, ‖f t‖ ≤ C := by
  obtain ⟨h₁,h₂,C,hC⟩ := compact_image isCompact_univ hf.continuousOn
  rw [image_univ] at h₁ h₂
  exact ⟨hf.stronglyMeasurable,h₁,h₂,C,fun t => hC t (mem_univ t)⟩

end Compact

/-- Item (10): the derivative of a compactly supported function has a finite supremum. -/
theorem derivative_bounded {χ : X → ℝ} (h : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    BddAbove (range fun x => ‖fderiv ℝ χ x‖) := by
  obtain ⟨C,hC⟩ := (h.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  exact ⟨C,forall_mem_range.mpr hC⟩

/-- Item (9): the derivative of `χ(·/R)` and its bound by the supremum of `Dχ`. -/
theorem rescaled_derivative {χ : X → ℝ} (h : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {R : ℝ}
    (hR : 0 < R) (x : X) :
    HasFDerivAt (fun y => χ (R⁻¹ • y))
      ((fderiv ℝ χ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ X)) x ∧
    ‖fderiv ℝ (fun y => χ (R⁻¹ • y)) x‖ ≤ R⁻¹ * ⨆ y, ‖fderiv ℝ χ y‖ := by
  have hd : HasFDerivAt (fun y => χ (R⁻¹ • y))
      ((fderiv ℝ χ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ X)) x :=
    ((h.differentiable (by simp)) (R⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul R⁻¹)
  refine ⟨hd,?_⟩
  rw [hd.fderiv,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  exact mul_le_mul_of_nonneg_left (le_ciSup (derivative_bounded h hc) _) (inv_nonneg.mpr hR.le)

/-- Item (8): a smooth cutoff supported in the open ball of radius two and equal to one near the
closed unit ball, extended by zero, with the derivative bounds of its rescalings. -/
theorem ball_cutoff : ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ ball 0 2 ∧ (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
    (∃ W : Set X, IsOpen W ∧ closedBall 0 1 ⊆ W ∧ ∀ x ∈ W, χ x = 1) ∧
    ∀ R, 0 < R → (∀ x, ‖x‖ ≤ R → χ (R⁻¹ • x) = 1) ∧ (∀ x, 2 * R ≤ ‖x‖ → χ (R⁻¹ • x) = 0) ∧
      ∀ x, ‖fderiv ℝ (fun y => χ (R⁻¹ • y)) x‖ ≤ R⁻¹ * ⨆ y, ‖fderiv ℝ χ y‖ := by
  obtain ⟨χ,h₀,W,hW,hK,-,h₁⟩ := Elliptic.ScalarChart.compact_cutoff
    (U := ⟨ball (0:X) 2,isOpen_ball⟩) (isCompact_closedBall (0:X) 1)
    (closedBall_subset_ball one_lt_two)
  have hs : ContDiff ℝ ∞ χ := χ.contDiff
  refine ⟨χ,hs,χ.hasCompactSupport,χ.tsupport_subset,h₀,⟨W,hW,hK,h₁⟩,fun R hR => ⟨fun x hx => ?_,
    fun x hx => ?_,fun x => (rescaled_derivative hs χ.hasCompactSupport hR x).2⟩⟩
  · refine h₁ _ (hK (mem_closedBall_zero_iff.mpr ?_))
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),inv_mul_le_iff₀ hR,mul_one]
    exact hx
  · refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have h := mem_ball_zero_iff.mp (χ.tsupport_subset hm)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),inv_mul_lt_iff₀ hR] at h
    linarith

/-- Item (15): the volume of a ball of `ℝ³` and the numerical bound for `π`. -/
theorem ball_volume (x : X) :
    (∀ r : ℝ, volume (ball x r) = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (4 * Real.pi / 3)) ∧
    (∀ r : ℝ, 0 < r → volume (ball x r) < ⊤ ∧
      (volume (ball x r)).toReal = 4 * Real.pi * r ^ 3 / 3) ∧ 3 < Real.pi :=
  ⟨fun r => (Optical.Lapse.FixedExterior.Background.ball_volume x r).1,
    fun r hr => ⟨measure_ball_lt_top,(Optical.Lapse.FixedExterior.Background.ball_volume x r).2 hr⟩,
    Real.pi_gt_three⟩

end Curvature.LowReference.Background
