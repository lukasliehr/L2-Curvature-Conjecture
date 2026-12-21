import Curvature.Interpolation
import Curvature.Sobolev.Gradient

/-!
# The Fourier-side quadratic minimum

For `sc:sharp:interpolation` (a), the minimizer is scalar
multiplication on the full frequency array. The estimate for
the order-one weighted multiplier holds for every positive
parameter, including those less than one.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal NNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Interpolation
open Sobolev (L2Class Domain Hs weight weight_pos continuous_weight)
open Curvature.Interpolation (Pair inclusion c c_pos)

variable {r s : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E]

def fraction (r a : ℝ) := r^2*a^2 / (1 + r^2*a^2)

def multiplier (r a : ℝ) := (1 + r^2*a^2)⁻¹

theorem fraction_nonneg (r a : ℝ) : 0 ≤ fraction r a := by
  unfold fraction
  positivity

theorem fraction_le (r a : ℝ) : fraction r a ≤ 1 :=
  (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)

theorem weighted_multiplier (hr : 0 < r) {a : ℝ} (ha : 0 < a) :
    a * multiplier r a ≤ 1/(2*r) := by
  unfold multiplier
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [sq_nonneg (1-r*a)]

variable [InnerProductSpace ℂ E]

theorem complete_square (r a : ℝ) (u v : E) :
    ‖u-v‖^2 + r^2 * (a^2 * ‖v‖^2) =
      fraction r a * ‖u‖^2 + (1+r^2*a^2) * ‖v - multiplier r a • u‖^2 := by
  have hp : 0 < 1+r^2*a^2 := by positivity
  have he : ⟪multiplier r a • u,v⟫_ℂ = multiplier r a • ⟪u,v⟫_ℂ := inner_smul_real_left u v _
  rw [norm_sub_rev v (multiplier r a • u),norm_sub_sq (𝕜 := ℂ),
    norm_sub_sq (𝕜 := ℂ),he,RCLike.smul_re,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  unfold fraction multiplier
  field_simp
  ring

def density (r : ℝ) (g : Domain d → E) (ξ : Domain d) :=
  fraction r (weight ξ) * ‖g ξ‖^2

def chosen (r : ℝ) (g : Domain d → E) (ξ : Domain d) :=
  multiplier r (weight ξ) • g ξ

theorem selected_mem (hr : 0 < r) (g : L2Class d E) :
    MemLp (fun ξ => weight ξ ^ (1:ℝ) • chosen r g ξ) 2 := by
  have h : Continuous (fun ξ : Domain d => multiplier r (weight ξ)) :=
    (continuous_const.add (continuous_const.mul (continuous_weight.pow 2))).inv₀
      (fun ξ => (show 0 < 1+r^2*weight ξ^2 by positivity).ne')
  simp only [Real.rpow_one,chosen]
  refine (Lp.memLp g).of_le_mul (c := 1/(2*r)) (continuous_weight.aestronglyMeasurable.smul
    (h.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))) ?_
  filter_upwards with ξ
  rw [← mul_smul,norm_smul,Real.norm_of_nonneg
    (mul_nonneg (weight_pos ξ).le (show 0 ≤ multiplier r (weight ξ) by unfold multiplier; positivity))]
  exact mul_le_mul_of_nonneg_right (weighted_multiplier hr (weight_pos ξ)) (norm_nonneg _)

omit [InnerProductSpace ℂ E] in
theorem density_integrable (r : ℝ) (g : L2Class d E) : Integrable (density r g) := by
  have h : Continuous (fun ξ : Domain d => fraction r (weight ξ)) :=
    (continuous_const.mul (continuous_weight.pow 2)).div
      (continuous_const.add (continuous_const.mul (continuous_weight.pow 2)))
      (fun ξ => (show 0 < 1+r^2*weight ξ^2 by positivity).ne')
  refine (Sobolev.l2_sq_integrable g).mono'
    (h.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g |>.norm.pow 2)) ?_
  filter_upwards with ξ
  rw [density,Real.norm_of_nonneg (mul_nonneg (fraction_nonneg _ _) (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (fraction_le _ _)

end Curvature.Sharp.Interpolation
