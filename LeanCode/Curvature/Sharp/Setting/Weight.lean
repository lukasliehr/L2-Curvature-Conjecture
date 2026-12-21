import Curvature.Sharp.Background.Polar
import Curvature.Sobolev.Threshold
import Curvature.Fourier.ProductL2.Slice
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The reciprocal plane weight

The exact inclusion constant in Definition 23.1 is the L² norm
of the reciprocal weight of order two. Its radial integral is
evaluated by an antiderivative on the positive half-line.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

private def profile (r : ℝ) := (1 + 4*π^2*r^2) ^ (-(2:ℝ))
private def primitive (r : ℝ) := -(8 * π^2)⁻¹ * (1 + 4*π^2*r^2)⁻¹

private theorem primitive_deriv (r : ℝ) :
    HasDerivAt primitive (r • profile r) r := by
  have hh := ((((hasDerivAt_id' r).pow 2).const_mul (4*π^2)).const_add 1).inv
    (by change 1 + 4*π^2*r^2 ≠ 0; positivity)
  have he := hh.const_mul (-(8 * π^2)⁻¹)
  have hp := Real.pi_pos
  refine he.congr_deriv ?_
  rw [profile,smul_eq_mul,Real.rpow_neg (by positivity),Real.rpow_two]
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem primitive_limit : Tendsto primitive atTop (𝓝 0) := by
  have hh : Tendsto (fun r : ℝ => 1 + 4*π^2*r^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop (by positivity))
  simpa only [mul_zero] using! hh.inv_tendsto_atTop.const_mul (-(8 * π^2)⁻¹)

theorem weight_integral :
    (∫ ξ : X, ‖weight ξ ^ (-(2:ℝ))‖^2) = (4*π)⁻¹ := by
  have hi : Integrable (fun x : X => profile ‖x‖) volume :=
    (Sobolev.weight_memLp_iff 2 2).mp (Sobolev.inverse_weight_memLp (by norm_num))
  simp_rw [Sobolev.inverse_weight_sq]
  change (∫ x : X, profile ‖x‖) = _
  rw [radial_integral profile,integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ => primitive_deriv r) (radial_integrable.mp hi) primitive_limit,
    primitive,smul_eq_mul]
  have hp := Real.pi_pos
  norm_num
  field_simp
  norm_num

theorem weight_sq :
    Sobolev.embeddingConstant 2 2 ^ 2 = ENNReal.ofReal ((4*π)⁻¹) := by
  rw [Sobolev.embeddingConstant,← weight_integral]
  have hi := Sobolev.inverse_weight_memLp (d := 2) (σ := 2) (by norm_num)
  rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hi.1).mp hi)
    (.of_forall fun _ => sq_nonneg _)]
  simpa only [← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)] using
    Fourier.ProductL2.slice_square volume (fun ξ : X => weight ξ ^ (-(2:ℝ)))

theorem weight_norm :
    (Sobolev.embeddingConstant 2 2).toReal = (4*π)^(-(1/2:ℝ)) := by
  have hh := congrArg ENNReal.toReal weight_sq
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)] at hh
  rw [Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,← Real.sqrt_inv,← hh,
    Real.sqrt_sq ENNReal.toReal_nonneg]

end Curvature.Sharp
