import Curvature.Sobolev.Fourier

/-!
# Exact inhomogeneous Fourier weight

To use mathlib's growth estimates with the manuscript's Fourier
normalization, first dilate frequency space by the linear map `ξ ↦ 2π • ξ`.
This retains all constants in the integer-order norm identities.
-/

noncomputable section

open FourierTransform MeasureTheory
open scoped Real SchwartzMap

namespace Curvature.Sobolev

variable {V : Type*} [NormedAddCommGroup V]

/-- The factor `a_d` of `st:fourier:conventions` (4). -/
def weight (ξ : V) : ℝ := √(1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)

theorem one_le_weight (ξ : V) : 1 ≤ weight ξ := by
  apply Real.one_le_sqrt.mpr
  exact le_add_of_nonneg_right (by positivity)

theorem weight_pos (ξ : V) : 0 < weight ξ := zero_lt_one.trans_le (one_le_weight ξ)

theorem weight_sq (ξ : V) : weight ξ ^ 2 = 1 + 4 * π ^ 2 * ‖ξ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp] theorem weight_neg (ξ : V) : weight (-ξ) = weight ξ := by
  simp [weight]

@[fun_prop] theorem continuous_weight : Continuous (weight : V → ℝ) := by
  unfold weight
  fun_prop

theorem weight_pow_mono {r s : ℝ} (hrs : r ≤ s) (ξ : V) :
    weight ξ ^ r ≤ weight ξ ^ s :=
  Real.rpow_le_rpow_of_exponent_le (one_le_weight ξ) hrs

theorem weight_pow_sub_le {r s : ℝ} (hrs : r ≤ s) (ξ : V) :
    weight ξ ^ (r - s) ≤ 1 := by
  simpa only [Real.rpow_zero] using weight_pow_mono (sub_nonpos.mpr hrs) ξ

theorem weight_cancel (s : ℝ) (ξ : V) :
    weight ξ ^ s * weight ξ ^ (-s) = 1 := by
  rw [← Real.rpow_add (weight_pos ξ), add_neg_cancel, Real.rpow_zero]

variable [InnerProductSpace ℝ V]

theorem weight_pow_scaled (s : ℝ) (ξ : V) :
    weight ξ ^ s = (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (s / 2) := by
  rw [weight, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π)]
  ring_nf

/-- All orders, including negative orders, act continuously on Schwartz space. -/
@[fun_prop]
theorem weight_pow_growth (s : ℝ) :
    (fun ξ : V ↦ weight ξ ^ s).HasTemperateGrowth := by
  simp_rw [weight_pow_scaled]
  let L : V →L[ℝ] V := (2 * π) • ContinuousLinearMap.id ℝ V
  exact (Function.hasTemperateGrowth_one_add_norm_sq_rpow V (s / 2)).comp L.hasTemperateGrowth

/-- The coefficient of `H¹` has the same `2π` as `schwartz_derivative`. -/
theorem weight_sq_coordinates {d : ℕ} (ξ : Domain d) :
    weight ξ ^ 2 = 1 + ∑ j, (2 * π * ξ j) ^ 2 := by
  rw [weight_sq, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.norm_eq_abs, sq_abs]
  ring

section Schwartz
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multiply Schwartz functions pointwise by the exact frequency weight. -/
def weightSchwartz (s : ℝ) : 𝓢(V, E) →L[ℂ] 𝓢(V, E) :=
  SchwartzMap.smulLeftCLM E (fun ξ ↦ Complex.ofReal (weight ξ ^ s))

@[simp] theorem weightSchwartz_apply (s : ℝ) (f : 𝓢(V, E)) (ξ : V) :
    weightSchwartz s f ξ = weight ξ ^ s • f ξ := by
  have hg : (fun ξ : V ↦ Complex.ofReal (weight ξ ^ s)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (weight_pow_growth s)
  rw [weightSchwartz, SchwartzMap.smulLeftCLM_apply_apply hg, Complex.coe_smul]

theorem weightSchwartz_add (s t : ℝ) (f : 𝓢(V, E)) :
    weightSchwartz s (weightSchwartz t f) = weightSchwartz (s + t) f := by
  ext ξ
  rw [weightSchwartz_apply, weightSchwartz_apply, weightSchwartz_apply,
      Real.rpow_add (weight_pos ξ), mul_smul]

@[simp] theorem weightSchwartz_zero (f : 𝓢(V, E)) : weightSchwartz 0 f = f := by
  ext ξ
  simp

/-- An explicit inverse on Schwartz space avoids any loss in the density step. -/
def weightEquiv (s : ℝ) : 𝓢(V, E) ≃L[ℂ] 𝓢(V, E) where
  toLinearMap := (weightSchwartz s).toLinearMap
  invFun := weightSchwartz (-s)
  left_inv f := by
    change weightSchwartz (-s) (weightSchwartz s f) = f
    rw [weightSchwartz_add, neg_add_cancel, weightSchwartz_zero]
  right_inv f := by
    change weightSchwartz s (weightSchwartz (-s) f) = f
    rw [weightSchwartz_add, add_neg_cancel, weightSchwartz_zero]
  continuous_toFun := (weightSchwartz s).continuous
  continuous_invFun := (weightSchwartz (-s)).continuous

end Schwartz
end Curvature.Sobolev
