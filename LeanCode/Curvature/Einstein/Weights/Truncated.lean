import Curvature.Weighted.Products.Gradient

/-!
# Bounded radial weights

The quotient defining the weights in `st:einstein-b:weights` uses the
standard Sobolev weight at two scales. Its differential is a multiple
of the inner product with the position vector, including at the origin.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Weights
open Sobolev (Domain)
open Weighted (weight weight_pos weight_ge_one weight_smooth weight_derivative)

def truncated (R : ℝ) (x : Domain 3) : ℝ := weight x / weight (R⁻¹ • x)

theorem truncated_eq (R : ℝ) (x : Domain 3) :
    truncated R x = Real.sqrt (1 + ‖x‖^2) / Real.sqrt (1 + ‖x‖^2 / R^2) := by
  rw [truncated,weight,weight,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    div_eq_inv_mul (‖x‖^2)]

theorem truncated_pos (R : ℝ) (x : Domain 3) : 0 < truncated R x :=
  div_pos (weight_pos _) (weight_pos _)

theorem truncated_smooth (R : ℝ) : ContDiff ℝ ∞ (truncated R) :=
  weight_smooth.div (weight_smooth.comp (f := fun x => R⁻¹ • x) (by fun_prop))
    (fun _ => (weight_pos _).ne')

private theorem weight_square (x : Domain 3) : weight x ^ 2 = 1 + ‖x‖^2 :=
  Real.sq_sqrt (by positivity)

private theorem scaled_square (R : ℝ) (x : Domain 3) :
    weight (R⁻¹ • x) ^ 2 = 1 + (R⁻¹)^2 * ‖x‖^2 := by
  rw [weight_square,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

variable {R S : ℝ}

theorem truncated_mono (hR : 1 ≤ R) (h : R ≤ S) (x : Domain 3) :
    truncated R x ≤ truncated S x := by
  have hp := zero_lt_one.trans_le hR
  apply div_le_div_of_nonneg_left (weight_pos _).le (weight_pos _)
  apply (sq_le_sq₀ (weight_pos _).le (weight_pos _).le).mp
  rw [scaled_square,scaled_square]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr (hp.le.trans h)) (inv_anti₀ hp h) _) (sq_nonneg _)) _

theorem truncated_bounds (hR : 1 ≤ R) (x : Domain 3) :
    1 ≤ truncated R x ∧ truncated R x ≤ min (weight x) R := by
  have hp := zero_lt_one.trans_le hR
  refine ⟨?_,le_min (div_le_self (weight_pos _).le (weight_ge_one _)) ?_⟩
  · have he : truncated 1 x = 1 := by simp [truncated,(weight_pos x).ne']
    exact he.ge.trans (truncated_mono le_rfl hR x)
  · apply (div_le_iff₀ (weight_pos _)).mpr
    apply (sq_le_sq₀ (weight_pos _).le (mul_pos hp (weight_pos _)).le).mp
    rw [mul_pow,scaled_square,weight_square,mul_add,mul_one,← mul_assoc,← mul_pow,
      mul_inv_cancel₀ hp.ne',one_pow,one_mul]
    exact add_le_add_left (one_le_pow₀ hR) _

theorem truncated_tendsto (x : Domain 3) :
    Tendsto (fun R : ℝ => truncated R x) atTop (𝓝 (weight x)) := by
  have ht : Tendsto (fun R : ℝ => R⁻¹ • x) atTop (𝓝 (0 : Domain 3)) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul
      (tendsto_const_nhds (x := x))
  have hd := (weight_smooth.continuous.tendsto 0).comp ht
  have h := (tendsto_const_nhds (x := weight x)).div hd (weight_pos 0).ne'
  rwa [show weight (0 : Domain 3) = 1 by simp [weight],div_one] at h

private theorem quotient_calc {a b t d z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : z/a = a/b * (t*(t*z)/b) + b*d) (he : b^2 - t^2 * a^2 = 1-t^2) :
    d = (1-t^2)/(b^3*a) * z := by
  field_simp at h ⊢
  linear_combination -h + z * he

theorem truncated_fderiv (R : ℝ) (x : Domain 3) :
    fderiv ℝ (truncated R) x =
      ((1 - (R⁻¹)^2) / (weight (R⁻¹ • x)^3 * weight x)) • innerSL ℝ x := by
  let d := fun y : Domain 3 => weight (R⁻¹ • y)
  have he : truncated R * d = weight := funext fun y =>
    div_mul_cancel₀ (weight y) (weight_pos _).ne'
  have hd := (weight_smooth.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹)
  have ht := ((truncated_smooth R).differentiable (by simp) x).hasFDerivAt.mul hd
  have hf := ht.fderiv
  change fderiv ℝ (truncated R * d) x = _ at hf
  rw [he] at hf
  ext v
  have h := DFunLike.congr_fun hf v
  simp only [smul_apply,add_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,weight_derivative,Function.comp_apply,
    inner_smul_left,inner_smul_right,conj_trivial,truncated] at h
  rw [smul_apply,smul_eq_mul,innerSL_apply_apply]
  apply quotient_calc (weight_pos x) (weight_pos (R⁻¹ • x)) h
  rw [scaled_square,weight_square]
  ring

theorem truncated_deriv (hR : 1 ≤ R) (x : Domain 3) :
    ‖fderiv ℝ (truncated R) x‖ ≤ 1 := by
  have hu : 0 ≤ 1 - (R⁻¹)^2 := sub_nonneg.mpr
    (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hR)) (inv_le_one_of_one_le₀ hR))
  have hp := mul_pos (pow_pos (weight_pos (R⁻¹ • x)) 3) (weight_pos x)
  rw [truncated_fderiv,norm_smul,Real.norm_of_nonneg (div_nonneg hu hp.le),
    innerSL_apply_norm,div_mul_eq_mul_div,div_le_one hp]
  exact (mul_le_of_le_one_left (norm_nonneg x) (sub_le_self _ (sq_nonneg _))).trans
    ((Weighted.norm_le_weight x).trans
      (le_mul_of_one_le_left (weight_pos x).le (one_le_pow₀ (weight_ge_one _))))

end Curvature.Einstein.Weights
