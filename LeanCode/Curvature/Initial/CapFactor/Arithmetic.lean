import Curvature.Initial.CapFactor.Basic

/-!
# Extracting the square root without dividing by the input norms
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

theorem square {a b : ℝ≥0∞} (h : a^2 ≤ b^2) : a ≤ b := by
  have he := ENNReal.rpow_le_rpow h (show (0:ℝ) ≤ 2⁻¹ by norm_num)
  rw [← ENNReal.rpow_two,← ENNReal.rpow_two,
    ENNReal.rpow_rpow_inv two_ne_zero,ENNReal.rpow_rpow_inv two_ne_zero] at he
  exact he

theorem scalar {a d k r l y D : ℝ} (ha : 0 < a) (hd : 0 < d) (hk : 0 ≤ k)
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hy : 0 ≤ y) (hD : 0 ≤ D) :
    2 * ENNReal.ofReal (2*k*D) * ENNReal.ofReal (r*l*y*D) =
      ENNReal.ofReal (a*d) * ENNReal.ofReal (√(4*k*r/a) * √(l*y/d) * D) ^ 2 := by
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem arithmetic {a d k r l y D : ℝ} (ha : 0 < a) (hd : 0 < d) (hk : 0 ≤ k)
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hy : 0 ≤ y) (hD : 0 ≤ D)
    {x b c f g : ℝ≥0∞} (h : ENNReal.ofReal (a*d) * x^2 ≤ 2 * g^2 * b * c)
    (hb : b ≤ ENNReal.ofReal (2*k*D) * f) (hc : c ≤ ENNReal.ofReal (r*l*y*D) * f) :
    x ≤ ENNReal.ofReal (√(4*k*r/a) * √(l*y/d) * D) * f * g := by
  apply square
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (mul_pos ha hd)).ne'
    ENNReal.ofReal_ne_top).mp
  refine h.trans ((mul_le_mul' (mul_le_mul_right hb _) hc).trans_eq ?_)
  conv_rhs => rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc,← scalar ha hd hk hr hl hy hD]
  ring

end Curvature.Initial.CapFactor
