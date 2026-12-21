import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Nonnegative power integrals

Part 3, `st:fe011-1:powers`. All measures are restrictions of real
Borel volume. At an infinite upper endpoint, the absence of a finite
integral of any power on the whole positive ray gives the value ∞.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Curvature

variable {q a b : ℝ}

theorem power_integral_finite (hq : 0 < q) (hb : 0 ≤ b) :
    (∫⁻ t in Ioo 0 b, ENNReal.ofReal (t ^ (q - 1))) =
      ENNReal.ofReal b ^ q / ENNReal.ofReal q := by
  have he : -1 < q - 1 := by linarith
  have hi : IntegrableOn (fun t => t ^ (q - 1)) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (intervalIntegral.intervalIntegrable_rpow' he)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] (fun t => t ^ (q - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using Real.rpow_nonneg ht.1.le _
  rw [restrict_Ioo_eq_restrict_Ioc,← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le hb,integral_rpow (Or.inl he),sub_add_cancel,
    Real.zero_rpow hq.ne',sub_zero,ENNReal.ofReal_div_of_pos hq,
    ENNReal.ofReal_rpow_of_nonneg hb hq.le]

theorem power_integral_ray (s : ℝ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s)) = ⊤ := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => t ^ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      Real.rpow_nonneg (mem_Ioi.mp ht).le _
  by_contra h
  exact not_integrableOn_Ioi_rpow s ⟨(measurable_id.pow_const s).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (lt_top_iff_ne_top.mpr h)⟩

/-- This includes the empty interval and the unbounded positive ray. -/
theorem power_integral (hq : 0 < q) (b : ℝ≥0∞) :
    (∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < b}, ENNReal.ofReal (t ^ (q - 1))) =
      b ^ q / ENNReal.ofReal q := by
  by_cases hb : b = ⊤
  · subst b
    rw [ENNReal.top_rpow_of_pos hq, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    simpa only [ENNReal.ofReal_lt_top,and_true,Ioi] using power_integral_ray (q - 1)
  have hset : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < b} = Ioo 0 b.toReal := by
    ext t
    rw [mem_setOf,mem_Ioo,← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hb]
    exact and_congr_right fun ht => by rw [ENNReal.toReal_ofReal ht.le]
  rw [hset,power_integral_finite hq ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hb]

theorem power_integral_tail (hq : 0 < q) (ha : 0 < a) :
    (∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (-q - 1))) =
      ENNReal.ofReal a ^ (-q) / ENNReal.ofReal q := by
  have he : -q - 1 < -1 := by linarith
  have hn : 0 ≤ᵐ[volume.restrict (Ioi a)] (fun t => t ^ (-q - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      Real.rpow_nonneg (ha.trans ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt he ha) hn,
    integral_Ioi_rpow_of_lt he ha,sub_add_cancel,neg_div_neg_eq,
    ENNReal.ofReal_div_of_pos hq,ENNReal.ofReal_rpow_of_pos ha]

theorem power_integral_endpoints (hq : 0 < q) (hb : 0 ≤ b) :
    let F (t : ℝ) := ENNReal.ofReal (t ^ (q - 1))
    let v := ENNReal.ofReal b ^ q / ENNReal.ofReal q
    (∫⁻ t in Ioc 0 b, F t) = v ∧ (∫⁻ t in Ico 0 b, F t) = v ∧ (∫⁻ t in Icc 0 b, F t) = v := by
  rw [← restrict_Ioo_eq_restrict_Ioc,← restrict_Ioo_eq_restrict_Ico,
    ← restrict_Ioo_eq_restrict_Icc]
  exact ⟨power_integral_finite hq hb,power_integral_finite hq hb,power_integral_finite hq hb⟩

theorem power_integral_tail_closed (hq : 0 < q) (ha : 0 < a) :
    (∫⁻ t in Ici a, ENNReal.ofReal (t ^ (-q - 1))) =
      ENNReal.ofReal a ^ (-q) / ENNReal.ofReal q := by
  rw [← restrict_Ioi_eq_restrict_Ici,power_integral_tail hq ha]

end Curvature
