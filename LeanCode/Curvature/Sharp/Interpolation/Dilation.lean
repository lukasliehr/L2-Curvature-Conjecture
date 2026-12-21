import Curvature.Sharp.Interpolation.Minimum
import Curvature.Heat.Dilation

/-!
# Scalar kernel for the Euclidean interpolation integral

The positive half-line change of variables uses the exact
inhomogeneous weight as dilation factor. This is the same
normalization as the abstract quadratic functional.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal NNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Interpolation
open Sobolev (L2Class Domain Hs weight weight_pos continuous_weight)
open Curvature.Interpolation (Pair inclusion c c_pos)

variable {r s : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E]

open Curvature.Interpolation (kernel integrable_kernel)

def scalar (s r a : ℝ) :=
  ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r ^ (-s)) ^ 2 * ENNReal.ofReal (fraction r a)

theorem scalar_identity {a : ℝ} (ha : 0 < a) (hr : 0 < r) :
    r⁻¹ * (r ^ (-s)) ^ 2 * fraction r a =
      a ^ (2*s) * (a * kernel s (a*r)) := by
  have hh : (r ^ (-s)) ^ 2 = (r ^ (2*s))⁻¹ := by
    rw [sq,← Real.rpow_add hr,show -s + -s = -(2*s) by ring,Real.rpow_neg hr.le]
  rw [kernel,Real.mul_rpow ha.le hr.le,Real.rpow_sub ha,Real.rpow_sub hr,
    Real.rpow_one,Real.rpow_one,hh,mul_pow,fraction]
  have ha' := Real.rpow_pos_of_pos ha (2*s)
  have hr' := Real.rpow_pos_of_pos hr (2*s)
  have he : 1 + a^2*r^2 = 1 + r^2*a^2 := by ring
  rw [he]
  field_simp

theorem scalar_integral (hs : s ∈ Ioo (0:ℝ) 1) {a : ℝ} (ha : 0 < a) :
    (∫⁻ r in Ioi (0:ℝ), scalar s r a) = ENNReal.ofReal (a ^ (2*s)) * ENNReal.ofReal (c s) := by
  obtain ⟨hi,he⟩ := Heat.time_dilation_on (integrable_kernel hs) ha
  have hh : (∫ r in Ioi (0:ℝ), a ^ (2*s) * (a * kernel s (a*r))) = a ^ (2*s) * c s := by
    rw [integral_const_mul]
    exact congrArg (a ^ (2*s) * ·) he
  have hp : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun r => a ^ (2*s) * (a * kernel s (a*r))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 0 ≤ a ^ (2*s) * (a * kernel s (a*r))
    rw [← scalar_identity ha hr]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hr)) (sq_nonneg _))
      (fraction_nonneg _ _)
  simp only [Heat.Time,smul_eq_mul] at hi
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),← hh,
    ofReal_integral_eq_lintegral_ofReal (hi.const_mul (a ^ (2*s))) hp]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have h : 0 < r := hr
  rw [scalar,← scalar_identity ha h,ENNReal.ofReal_mul
    (mul_nonneg (inv_nonneg.mpr h.le) (sq_nonneg _)),ENNReal.ofReal_mul
    (inv_nonneg.mpr h.le),ENNReal.ofReal_pow (Real.rpow_nonneg h.le _)]

end Curvature.Sharp.Interpolation
