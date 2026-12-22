import Curvature.Calculus.MatrixBounds
import Curvature.Elliptic.ScalarChart.Coefficients.Derivative
import Mathlib.Algebra.Order.Chebyshev

/-!
# Pointwise bounds for the coefficients of a chart metric

Part 7, the first two bounds of `st:fd038-2:coefficients`. Matrices carry the Frobenius
norm and derivative arrays the square sum over the coordinate directions. The quadratic
bounds make `g⁻¹` an operator of norm at most two. This is applied column by column in
`g⁻¹ - I = -g⁻¹ (g - I)` and in the derivative formulas. The drift is
`bʲ = ∑ᵢ ∂ᵢ gⁱʲ + ρ⁻¹ ∑ᵢ gⁱʲ ∂ᵢ ρ`.
-/

open Set Matrix
open scoped ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open Sobolev (axis classicalGradient gradient_norm_sq Gradient)

/-- A bound in each direction gives the same bound for the derivative arrays. -/
theorem gradient_le {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] {c : ℝ}
    (hc : 0 ≤ c) {A : Form V} {B : Form W} (h : ∀ i, ‖A i‖ ≤ c * ‖B i‖) : ‖A‖ ≤ c * ‖B‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, gradient_norm_sq, gradient_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) _

/-- The contraction of the derivative slot with the first matrix slot. -/
theorem contraction_le (T : Form Mat) :
    ‖(WithLp.toLp 2 fun j => ∑ i, T i i j : Point)‖ ≤ √3 * ‖T‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq, gradient_norm_sq]
  simp only [frobenius_norm_sq]
  calc
    _ ≤ ∑ j, (3:ℝ) * ∑ i, T i i j ^ 2 := Finset.sum_le_sum fun j _ => by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => T i i j)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
      exact Finset.single_le_sum (f := fun k => ∑ j, T i k j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem trace_le (A B : Mat) : |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  have hb : ‖B‖ ^ 2 = ∑ z : Index × Index, B z.2 z.1 ^ 2 := by
    rw [← frobenius_transpose, frobenius_norm_sq, Fintype.sum_prod_type]
    rfl
  have ht : (A * B).trace = ∑ z : Index × Index, A z.1 z.2 * B z.2 z.1 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [mul_pow, ht, hb, frobenius_norm_sq, ← Fintype.sum_prod_type' fun i j => A i j ^ 2]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem operator_le {A : Mat} (hs : A.IsSymm) (h : ∀ v : Point,
    (1/2:ℝ) * ‖v‖^2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ 2 * ‖v‖^2) :
    ‖euclideanOperator A‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  refine DifferenceQuotient.matrix_bound hs (by norm_num : (0:ℝ) < 1/2) (by norm_num) fun v => ?_
  rw [real_inner_comm]
  simpa only [matrix_form_inner] using! h v

namespace Metric
variable {g : Field Mat} (hg : Metric g) (x : Point)
include hg

/-- The inverse metric has the same quadratic form bounds. -/
theorem inverse_bounds (v : Point) :
    (1/2:ℝ) * ‖v‖^2 ≤ v.ofLp ⬝ᵥ (g x)⁻¹ *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ (g x)⁻¹ *ᵥ v.ofLp ≤ 2 * ‖v‖^2 := by
  have h := (positive_matrix_bounds (hg.symmetric x) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (hg.bounds x)).2.2 v
  rwa [one_div, inv_inv, ← one_div] at h

theorem operator_bounds : ‖euclideanOperator (g x)‖ ≤ 2 ∧ ‖euclideanOperator (g x)⁻¹‖ ≤ 2 :=
  ⟨operator_le (hg.symmetric x) (hg.bounds x),
    operator_le (hg.symmetric x).inv (hg.inverse_bounds x)⟩

theorem unit_det : IsUnit (g x).det := (hg.positive x).det_pos.ne'.isUnit

/-- `|g⁻¹ - I| ≤ 2 |g - I|`. -/
theorem inverse_sub : ‖(g x)⁻¹ - 1‖ ≤ 2 * ‖g x - 1‖ := by
  have he : (g x)⁻¹ - 1 = (g x)⁻¹ * (1 - g x) := by
    rw [mul_sub, mul_one, nonsing_inv_mul _ (hg.unit_det x)]
  rw [he, norm_sub_rev (g x) 1]
  exact (MatrixBounds.frobenius_mul _ _).trans
    (mul_le_mul_of_nonneg_right (hg.operator_bounds x).2 (norm_nonneg _))

/-- `|∂ g⁻¹| ≤ 4 |∂ g|` in every direction. -/
theorem inverse_direction (v : Point) :
    ‖fderiv ℝ (fun y => (g y)⁻¹) x v‖ ≤ 4 * ‖fderiv ℝ g x v‖ := by
  have hi := (hg.operator_bounds x).2
  have hs : ((g x)⁻¹)ᵀ = (g x)⁻¹ := (hg.symmetric x).inv
  rw [(hg.spatial_derivative x v).1, neg_mul, neg_mul, norm_neg, mul_assoc]
  refine (MatrixBounds.frobenius_mul _ _).trans ?_
  have h₂ : ‖fderiv ℝ g x v * (g x)⁻¹‖ ≤ 2 * ‖fderiv ℝ g x v‖ := by
    rw [← frobenius_transpose, transpose_mul, hs]
    refine (MatrixBounds.frobenius_mul _ _).trans ?_
    rw [frobenius_transpose]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  calc
    _ ≤ 2 * (2 * ‖fderiv ℝ g x v‖) := mul_le_mul hi h₂ (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- `|∂ ρ| ≤ √3 ρ |∂ g|` in every direction. -/
theorem density_direction (v : Point) :
    ‖fderiv ℝ (ρ g) x v‖ ≤ √3 * ρ g x * ‖fderiv ℝ g x v‖ := by
  have hp := hg.density_pos x
  have hi : ‖(g x)⁻¹‖ ≤ √3 * 2 := (MatrixBounds.frobenius_le _).trans (by
    simpa using mul_le_mul_of_nonneg_left (hg.operator_bounds x).2 (Real.sqrt_nonneg 3))
  rw [(hg.spatial_derivative x v).2, norm_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs]
  calc
    _ ≤ 1/2 * ρ g x * (√3 * 2 * ‖fderiv ℝ g x v‖) := by
      refine mul_le_mul_of_nonneg_left ((trace_le _ _).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
    _ = _ := by ring

theorem gradient_inverse :
    ‖classicalGradient (fun y => (g y)⁻¹) x‖ ≤ 4 * ‖classicalGradient g x‖ :=
  gradient_le (by norm_num) fun i => hg.inverse_direction x (axis i)

theorem gradient_density :
    ‖classicalGradient (ρ g) x‖ ≤ √3 * ρ g x * ‖classicalGradient g x‖ :=
  gradient_le (mul_nonneg (Real.sqrt_nonneg _) (hg.density_pos x).le) fun i =>
    hg.density_direction x (axis i)

/-- The drift as the divergence of the inverse metric and a logarithmic density term. -/
theorem b_eq : b g x =
    (WithLp.toLp 2 fun j => ∑ i, classicalGradient (fun y => (g y)⁻¹) x i i j) +
      (ρ g x)⁻¹ • euclideanOperator (g x)⁻¹ (classicalGradient (ρ g) x) := by
  have hp := (hg.density_pos x).ne'
  have hd := hg.density_smooth.differentiable (by simp) x
  have hi := hg.inverse_smooth.differentiable (by simp) x
  refine PiLp.ext fun j => ?_
  have he (i : Index) : fderiv ℝ (fun y => q g y i j) x (axis i) =
      ρ g x * classicalGradient (fun y => (g y)⁻¹) x i i j +
        (g x)⁻¹ i j * classicalGradient (ρ g) x i := by
    have hc : DifferentiableAt ℝ (fun y => (g y)⁻¹ i j) x :=
      (RicciCoordinates.coord i j).differentiableAt.comp x hi
    have hq := fderiv_fun_mul hd hc
    have ht := RicciCoordinates.part_coord hi i i j
    refine (congrArg (· (axis i)) hq).trans ?_
    change ρ g x * fderiv ℝ (fun y => (g y)⁻¹ i j) x (axis i) + (g x)⁻¹ i j * _ = _
    rw [show fderiv ℝ (fun y => (g y)⁻¹ i j) x (axis i) = _ from ht]
    rfl
  rw [b_entry]
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, inv_mul_cancel_left₀ hp]
  have hs : (∑ i, (g x)⁻¹ i j * classicalGradient (ρ g) x i) =
      euclideanOperator (g x)⁻¹ (classicalGradient (ρ g) x) j :=
    Finset.sum_congr rfl fun i _ =>
      congrArg (· * classicalGradient (ρ g) x i) ((hg.symmetric x).inv.apply j i)
  rw [hs]
  rfl

theorem drift_bound : ‖b g x‖ ≤ 11 * ‖classicalGradient g x‖ := by
  have hp := hg.density_pos x
  have h₃ : 6 * √3 ≤ 11 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn := norm_nonneg (classicalGradient g x)
  rw [hg.b_eq x]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖(WithLp.toLp 2 fun j => ∑ i, classicalGradient (fun y => (g y)⁻¹) x i i j : Point)‖ ≤
      √3 * (4 * ‖classicalGradient g x‖) := (contraction_le _).trans
    (mul_le_mul_of_nonneg_left (hg.gradient_inverse x) (Real.sqrt_nonneg _))
  have h₂ : ‖(ρ g x)⁻¹ • euclideanOperator (g x)⁻¹ (classicalGradient (ρ g) x)‖ ≤
      2 * √3 * ‖classicalGradient g x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_le_iff₀ hp]
    calc
      _ ≤ 2 * (√3 * ρ g x * ‖classicalGradient g x‖) :=
        ((euclideanOperator (g x)⁻¹).le_of_opNorm_le (hg.operator_bounds x).2 _).trans
          (mul_le_mul_of_nonneg_left (hg.gradient_density x) (by norm_num))
      _ = _ := by ring
  nlinarith

/-- The coefficient bound with an explicit absolute constant. -/
theorem coefficient_bound :
    ‖classicalGradient (fun y => (g y)⁻¹) x‖ + ‖classicalGradient (ρ g) x‖ + ‖b g x‖ ≤
      20 * ‖classicalGradient g x‖ := by
  have hn := norm_nonneg (classicalGradient g x)
  have hd : densityBound ^ 2 = 8 := by
    rw [densityBound, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h₅ : √3 * ρ g x ≤ 5 := by
    refine (mul_le_mul_of_nonneg_left (hg.bounds_q x).2.1 (Real.sqrt_nonneg _)).trans ?_
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num), hd]
    norm_num
  have h₁ := hg.gradient_inverse x
  have h₂ := (hg.gradient_density x).trans (mul_le_mul_of_nonneg_right h₅ hn)
  have h₃ := hg.drift_bound x
  linarith

end Metric

/-- One absolute constant for all chart metrics and all points. -/
theorem coefficient_bounds : ∃ C : ℝ, 0 < C ∧ ∀ g : Field Mat, Metric g → ∀ x,
    ‖(g x)⁻¹ - 1‖ ≤ 2 * ‖g x - 1‖ ∧
    ‖classicalGradient (fun y => (g y)⁻¹) x‖ + ‖classicalGradient (ρ g) x‖ + ‖b g x‖ ≤
      C * ‖classicalGradient g x‖ :=
  ⟨20, by norm_num, fun _ hg x => ⟨hg.inverse_sub x, hg.coefficient_bound x⟩⟩

end Curvature.Elliptic.ScalarChart
