import Curvature.Calculus.Powers

/-!
# Real and extended power integrals

Part 6, Lemma 31.4 (`st:xb-033:positive-power-integrals`). The measures
are restrictions of Borel Lebesgue measure on the real line.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Curvature.PositivePowers

variable {R a : ℝ}

/-- The integrable power at the origin on a bounded positive interval. -/
theorem bounded (hR : 0 < R) (ha : -1 < a) :
    IntegrableOn (fun t => t ^ a) (Ioo 0 R) ∧
    (∫ t in Ioo 0 R, t ^ a) = R ^ (a + 1) / (a + 1) ∧
    (∫⁻ t in Ioo 0 R, ENNReal.ofReal (t ^ a)) =
      ENNReal.ofReal (R ^ (a + 1) / (a + 1)) := by
  have hp : 0 < a + 1 := by linarith
  refine ⟨(intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr ha, ?_, ?_⟩
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl ha), Real.zero_rpow hp.ne', sub_zero]
  · simpa only [add_sub_cancel_right, ENNReal.ofReal_div_of_pos hp,
      ENNReal.ofReal_rpow_of_pos hR] using power_integral_finite hp hR.le

/-- The integrable power at infinity on a positive ray. -/
theorem tail (hR : 0 < R) (ha : a < -1) :
    IntegrableOn (fun t => t ^ a) (Ioi R) ∧
    (∫ t in Ioi R, t ^ a) = R ^ (a + 1) / (-a - 1) ∧
    (∫⁻ t in Ioi R, ENNReal.ofReal (t ^ a)) =
      ENNReal.ofReal (R ^ (a + 1) / (-a - 1)) := by
  have hp : 0 < -a - 1 := by linarith
  have he : -(-a - 1) = a + 1 := by ring
  refine ⟨integrableOn_Ioi_rpow_of_lt ha hR, ?_, ?_⟩
  · rw [integral_Ioi_rpow_of_lt ha hR, ← he, neg_div_neg_eq]
  · simpa only [he, add_sub_cancel_right, ENNReal.ofReal_div_of_pos hp,
      ENNReal.ofReal_rpow_of_pos hR] using power_integral_tail hp hR

end Curvature.PositivePowers
