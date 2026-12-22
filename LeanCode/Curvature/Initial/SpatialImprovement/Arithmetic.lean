import Curvature.Initial.Improvement

/-!
# Numerical choices for spatial improvement

For `st:PI-regx:forced-strip:improve`, choose d = 32A and the
smallness scale before any trial prefix. The square terms in
the geometry estimate keep the extra ε until using d⁴ ε ≤ 1.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SpatialImprovement
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box frame Prepared)
open RicciCoordinates (Mat form field)
open Local (rotate)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


structure Rates (A d ε : ℝ) : Prop where
  lower : 1 ≤ A
  fixed : d = 32 * A
  positive : 0 < ε
  small : ε ≤ (d^5)⁻¹

namespace Rates
variable {A d ε : ℝ} (h : Rates A d ε)
include h

theorem size : 2 ≤ d := by linarith only [h.lower,h.fixed]

theorem d_one : 1 ≤ d := one_le_two.trans h.size

theorem d_four : d^4 * ε ≤ 1 := by
  have hd := zero_lt_one.trans_le h.d_one
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.d_one
    (by decide : 4 ≤ 5)) h.positive.le).trans ?_
  exact (mul_le_mul_of_nonneg_left h.small (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))

theorem heat : A * ((1+d^4*ε)*ε) ≤ 1/2 * d * ε := by
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h.positive.le
  nlinarith only [h.d_four,h.fixed,h.lower,
    mul_le_mul_of_nonneg_left h.d_four (zero_le_one.trans h.lower)]

theorem curvature : A * ((d+d^4*ε)*ε) ≤ 1/4 * d^2 * ε := by
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h.positive.le
  have hh := mul_le_mul_of_nonneg_left h.d_four (zero_le_one.trans h.lower)
  nlinarith only [hh,h.fixed,h.lower,mul_le_mul_of_nonneg_left h.size (zero_le_one.trans h.lower),
    congrArg (· * d) h.fixed]

theorem heat_linear :
    (1+d^4*ε)*ε ≤ d^2*ε :=
  mul_le_mul_of_nonneg_right (by nlinarith [h.d_four,h.size]) h.positive.le

theorem curvature_linear :
    (d+d^4*ε)*ε ≤ d^2*ε :=
  mul_le_mul_of_nonneg_right (by nlinarith [h.d_four,h.size]) h.positive.le

theorem square : (A * (d^2 * ε))^2 ≤ A^2 * ε := by
  have he := mul_le_mul_of_nonneg_right h.d_four h.positive.le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (he.trans_eq (one_mul ε)) (sq_nonneg A))
  ring

theorem budget : 5 * (A * (d^2 * ε)) + 2 * (A^2 * ε) ≤ d^3 * ε := by
  have hh := mul_le_mul_of_nonneg_right h.lower (sq_nonneg A)
  rw [h.fixed]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (show 5 * A * (32*A)^2 + 2*A^2 ≤ (32*A)^3 from by nlinarith only [hh,sq_nonneg A]) h.positive.le)
  ring

theorem linear_budget :
    5 * (A * (d^2 * ε)) ≤ d^3 * ε :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (mul_nonneg (sq_nonneg A) h.positive.le))).trans h.budget

theorem ext_linear :
    5 * ENNReal.ofReal (A * (d^2 * ε)) ≤ ENNReal.ofReal (d^3 * ε) := by
  rw [show (5:ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5)]
  exact ENNReal.ofReal_le_ofReal h.linear_budget

theorem ext_budget :
    5 * ENNReal.ofReal (A * (d^2 * ε)) + 2 * ENNReal.ofReal (A^2 * ε) ≤
      ENNReal.ofReal (d^3 * ε) := by
  have ha := zero_lt_one.trans_le h.lower
  have he := h.positive
  rw [show (5:ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h.budget

end Rates
end Curvature.Initial.SpatialImprovement
