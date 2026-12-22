import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Integrating the velocity bound along a column

For `st:fd094-1:velocity`, charge the nonnegative acceleration to the
whole interval. The constant term is integrated only up to the chosen
time, including when that time is zero.
-/

open Filter MeasureTheory Set

namespace Curvature.Exterior.Velocity

theorem increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S r C B : ℝ} {V : ℝ → E} {A : ℝ → ℝ} (hr : r ∈ Icc 0 S) (hc : 0 ≤ C)
    (hV : ContinuousOn V (Icc 0 S)) (hA : ContinuousOn A (Icc 0 S))
    (ha : ∀ t ∈ Icc 0 S, 0 ≤ A t)
    (hd : ∀ t ∈ Ioo 0 S, ∃ v, HasDerivAt V v t ∧ ‖v‖ ≤ C * A t + B) :
    ‖V r - V 0‖ ≤ C * (∫ t in Icc (0:ℝ) S, A t) + B * r := by
  have hS := hr.1.trans hr.2
  have hs : Icc (0:ℝ) r ⊆ Icc 0 S := Icc_subset_Icc_right hr.2
  have hi : IntervalIntegrable (fun t => C * A t) volume 0 r :=
    (continuousOn_const.mul (hA.mono hs)).intervalIntegrable_of_Icc hr.1
  have he : ‖V r - V 0‖ ≤ ∫ t in (0:ℝ)..r, C * A t + B := by
    refine norm_sub_le_integral_of_norm_deriv_le_of_le hr.1 (hV.mono hs)
      (fun t ht => ?_) (.of_forall fun t ht => ?_) (hi.add intervalIntegrable_const)
    · obtain ⟨_,hv,_⟩ := hd t (Ioo_subset_Ioo_right hr.2 ht)
      exact hv.differentiableAt.differentiableWithinAt
    · obtain ⟨_,hv,hb⟩ := hd t (Ioo_subset_Ioo_right hr.2 ht)
      rwa [hv.deriv]
  have hle := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hr.1 hr.2
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ha t (Ioc_subset_Icc_self ht))
    (hA.intervalIntegrable_of_Icc hS)
  rw [intervalIntegral.integral_add hi intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm r] at he
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hle hc) le_rfl)

end Curvature.Exterior.Velocity
