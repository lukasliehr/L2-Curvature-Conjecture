import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Rescaling an extended square integral

`st:fd008-1:square-integral`. The two nonnegative scalars are finite,
so the extended integral rule applies without a measurability condition
on the integrand. It covers zero factors and infinite integrals.
-/

open MeasureTheory Set
open scoped ENNReal Real

namespace Curvature.SpatialScaling

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (A : Set Z)
    (F : Z → ℝ≥0∞) {a b r : ℝ}

theorem square_integral (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ x in A, ENNReal.ofReal a * F x ∂(ENNReal.ofReal b • μ)) ^ (1/2:ℝ) =
      ENNReal.ofReal (√(a*b)) * (∫⁻ x in A, F x ∂μ) ^ (1/2:ℝ) := by
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, mul_comm (ENNReal.ofReal b),
    ← ENNReal.ofReal_mul ha, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ha hb) (by norm_num), Real.sqrt_eq_rpow]

theorem square_integral_of_eq (ha : 0 ≤ a) (hb : 0 ≤ b) {G : Z → ℝ≥0∞}
    (hG : ∀ x, G x = ENNReal.ofReal a * F x) :
    (∫⁻ x in A, G x ∂(ENNReal.ofReal b • μ)) ^ (1/2:ℝ) =
      ENNReal.ofReal (√(a*b)) * (∫⁻ x in A, F x ∂μ) ^ (1/2:ℝ) := by
  simp_rw [hG]
  exact square_integral μ A F ha hb

theorem square_factor (hr : 0 < r) (j : ℕ) :
    √(r ^ (2*j+4) * (r^3)⁻¹) = r ^ ((j:ℝ) + 1/2) := by
  rw [show 2*j+4 = (2*j+1) + 3 from rfl, pow_add, mul_inv_cancel_right₀ (pow_ne_zero 3 hr.ne'),
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  congr 1
  push_cast
  ring

theorem square_integral_order (hr : 0 < r) (j : ℕ) :
    (∫⁻ x in A, ENNReal.ofReal (r ^ (2*j+4)) * F x ∂(ENNReal.ofReal ((r^3)⁻¹) • μ)) ^ (1/2:ℝ) =
      ENNReal.ofReal (r ^ ((j:ℝ) + 1/2)) * (∫⁻ x in A, F x ∂μ) ^ (1/2:ℝ) := by
  rw [square_integral μ A F (by positivity) (by positivity), square_factor hr]

end Curvature.SpatialScaling
