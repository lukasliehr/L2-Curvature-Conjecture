import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Increments on a compact interval

Lemma `st:xb-093:interval-increment`. The function and its derivative are continuous on
the closed interval, and the derivative is only assumed at interior points.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

variable {a b C : ℝ} {E : Type*} [NormedAddCommGroup E] {u v : ℝ → E}

section Banach

variable [NormedSpace ℝ E] [CompleteSpace E] (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (h : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t)
include hab hu hv h

theorem increment : u b - u a = ∫ t in a..b, v t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hu h
    (hv.intervalIntegrable_of_Icc hab)).symm

theorem increment_norm (hC : ∀ t ∈ Icc a b, ‖v t‖ ≤ C) : ‖u b - u a‖ ≤ (b - a) * C := by
  rw [increment hab hu hv h,mul_comm,← abs_of_nonneg (sub_nonneg.mpr hab)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hC t ?_
  rw [uIoc_of_le hab] at ht
  exact Ioc_subset_Icc_self ht

end Banach

/-- The increment of the squared norm in a real Hilbert space. -/
theorem increment_sq [InnerProductSpace ℝ E] (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t) :
    ‖u b‖ ^ 2 - ‖u a‖ ^ 2 = ∫ t in a..b, 2 * ⟪u t,v t⟫ :=
  increment hab (hu.norm.pow 2) (continuousOn_const.mul (hu.inner hv)) fun t ht => (h t ht).norm_sq

end Curvature.Optical.Buffer
