import Curvature.Sobolev.Product.Recurrence
import Curvature.Sharp.Setting.Weight

/-!
# Comparing the two embedding constants

Compute the fourth-order integral in the same Fourier normalization
as the second-order plane bound. The common constant is used only
after the leading-term inequality is proved.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Sobolev.Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def profile (r : ℝ) := (1 + 4*π^2*r^2) ^ (-(4:ℝ))
private def primitive (r : ℝ) := -(24*π^2)⁻¹ * ((1+4*π^2*r^2)⁻¹)^3

private theorem primitive_derivative (r : ℝ) : HasDerivAt primitive (r • profile r) r := by
  have hh := ((((hasDerivAt_id' r).pow 2).const_mul (4*π^2)).const_add 1).inv
    (by change 1 + 4*π^2*r^2 ≠ 0; positivity)
  have he := (hh.pow 3).const_mul (-(24*π^2)⁻¹)
  have hp := Real.pi_pos
  refine he.congr_deriv ?_
  rw [profile,smul_eq_mul,Real.rpow_neg (by positivity),
    show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast]
  norm_num [Pi.pow_apply,Pi.inv_apply,inv_pow]
  field_simp
  ring

private theorem primitive_limit : Tendsto primitive atTop (𝓝 0) := by
  have hh : Tendsto (fun r : ℝ => 1 + 4*π^2*r^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop (by positivity))
  simpa only [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] using! (hh.inv_tendsto_atTop.pow 3).const_mul (-(24 * π^2)⁻¹)

theorem weight_four :
    (∫ ξ : X, ‖weight ξ ^ (-(4:ℝ))‖^2) = (12*π)⁻¹ := by
  have hi : Integrable (fun x : X => profile ‖x‖) volume :=
    (weight_memLp_iff 2 4).mp (inverse_weight_memLp (by norm_num))
  simp_rw [inverse_weight_sq]
  change (∫ x : X, profile ‖x‖) = _
  rw [Sharp.radial_integral profile,integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ => primitive_derivative r) (Sharp.radial_integrable.mp hi) primitive_limit,
    primitive,smul_eq_mul]
  have hp := Real.pi_pos
  norm_num
  field_simp
  norm_num

theorem c_four_sq : c 4 ^ 2 = (12*π)⁻¹ := by
  have h : embeddingConstant 2 4 ^ 2 = ENNReal.ofReal ((12*π)⁻¹) := by
    rw [embeddingConstant,← weight_four]
    have hi := inverse_weight_memLp (d := 2) (σ := 4) (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hi.1).mp hi)
      (.of_forall fun _ => sq_nonneg _)]
    simpa only [← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)] using
      Fourier.ProductL2.slice_square volume (fun ξ : X => weight ξ ^ (-(4:ℝ)))
  rw [c,← ENNReal.toReal_pow,h,ENNReal.toReal_ofReal (by positivity)]

theorem c_relation : c 2 = √3 * c 4 := by
  apply (sq_eq_sq₀ (c_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (c_nonneg _))).mp
  have he := congrArg ENNReal.toReal Sharp.weight_sq
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)] at he
  rw [mul_pow,Real.sq_sqrt (by norm_num),c_four_sq]
  change (embeddingConstant 2 2).toReal ^ 2 = _
  rw [he]
  have := Real.pi_pos
  field_simp
  norm_num

def C244 := 8 * c 4

theorem c_bound : 16 * c 2 ≤ 8 * C244 := by
  rw [C244,c_relation]
  have he : √3 ≤ 4 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  nlinarith [mul_le_mul_of_nonneg_right he (c_nonneg 4)]

end Curvature.Sobolev.Product
