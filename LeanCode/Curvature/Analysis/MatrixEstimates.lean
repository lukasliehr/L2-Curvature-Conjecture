import Curvature.Analysis.PositiveMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Euclidean matrix estimates

Lemma 17.5 (`st:fm019-1:matrix-estimates`, part03.tex lines 6552–6582).
The matrix norm in this file is the Frobenius norm. The Euclidean
operator norm belongs to the induced continuous linear map. The Gram
determinant estimate also applies to the differential in Lemma 10.68.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Curvature

variable {n : ℕ}

def euclideanOperator (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap A.toEuclideanLin

theorem euclideanOperator_apply (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanOperator A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

theorem euclideanOperator_mul (A B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanOperator (A * B) x = euclideanOperator A (euclideanOperator B x) := by
  simp only [euclideanOperator_apply, Matrix.mulVec_mulVec]

theorem euclideanOperator_one (x : EuclideanSpace ℝ (Fin n)) :
    euclideanOperator 1 x = x := by rw [euclideanOperator_apply, Matrix.one_mulVec]

theorem euclideanOperator_det (A : Matrix (Fin n) (Fin n) ℝ) :
    (euclideanOperator A).toLinearMap.det = A.det :=
  LinearMap.det_toLpLin 2 A

theorem gram_matrix_form (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ (Aᵀ * A) *ᵥ x.ofLp = ‖euclideanOperator A x‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

theorem matrix_det_bounds {A : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x, a * ‖x‖ ≤ ‖euclideanOperator A x‖ ∧ ‖euclideanOperator A x‖ ≤ b * ‖x‖) :
    a ^ n ≤ |A.det| ∧ |A.det| ≤ b ^ n := by
  have hb := ha.trans_le hab
  have hs : (Aᵀ * A).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  have hg (x : EuclideanSpace ℝ (Fin n)) :
      a ^ 2 * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Aᵀ * A) *ᵥ x.ofLp ∧
      x.ofLp ⬝ᵥ (Aᵀ * A) *ᵥ x.ofLp ≤ b ^ 2 * ‖x‖ ^ 2 := by
    rw [gram_matrix_form, ← mul_pow, ← mul_pow]
    exact ⟨pow_le_pow_left₀ (by positivity) (h x).1 _, pow_le_pow_left₀ (norm_nonneg _) (h x).2 _⟩
  have hd := (positive_matrix_bounds hs (sq_pos_of_pos ha)
    (pow_le_pow_left₀ ha.le hab _) hg).2.1
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, ← sq_abs A.det, pow_right_comm a,
    pow_right_comm b] at hd
  exact ⟨le_of_sq_le_sq hd.1 (abs_nonneg _), le_of_sq_le_sq hd.2 (by positivity)⟩

theorem matrix_orthogonal_range (A : Matrix (Fin n) (Fin n) ℝ) :
    (LinearMap.range A.toEuclideanLin)ᗮ = LinearMap.ker (Aᵀ).toEuclideanLin := by
  rw [LinearMap.orthogonal_range, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp

private def matrixRow (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A i)

private theorem inner_row (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ⟪x, matrixRow A i⟫ = euclideanOperator A x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

theorem frobenius_norm_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem matrix_rows_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i, ‖matrixRow A i‖ ^ 2 := by
  rw [frobenius_norm_sq]
  exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.real_norm_sq_eq (matrixRow A i)).symm

theorem matrix_basis_sum (A : Matrix (Fin n) (Fin n) ℝ)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ‖A‖ ^ 2 = ∑ j, ‖euclideanOperator A (e j)‖ ^ 2 := by
  rw [matrix_rows_sq]
  simp_rw [EuclideanSpace.real_norm_sq_eq (euclideanOperator A _)]
  rw [Finset.sum_comm (f := fun j i => (euclideanOperator A (e j) i) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [inner_row, Real.norm_eq_abs, sq_abs] using
    (e.sum_sq_norm_inner_right (matrixRow A i)).symm

theorem opNorm_le_frobenius (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖euclideanOperator A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq (euclideanOperator A x), mul_pow, matrix_rows_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← inner_row, ← sq_abs, ← mul_pow, mul_comm ‖matrixRow A i‖]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

theorem frobenius_transpose (A : Matrix (Fin n) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq, frobenius_norm_sq, Finset.sum_comm]
  rfl

theorem frobenius_left (A : Matrix (Fin n) (Fin n) ℝ) {U : Matrix (Fin n) (Fin n) ℝ}
    (hu : Uᵀ * U = 1) : ‖U * A‖ = ‖A‖ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [matrix_basis_sum _ e, matrix_basis_sum _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [euclideanOperator_mul, ← gram_matrix_form, hu, matrix_form_inner]
  change ⟪_, euclideanOperator 1 _⟫ = _
  rw [euclideanOperator_one, real_inner_self_eq_norm_sq]

theorem frobenius_right (A : Matrix (Fin n) (Fin n) ℝ) {U : Matrix (Fin n) (Fin n) ℝ}
    (hu : Uᵀ * U = 1) : ‖A * U‖ = ‖A‖ := by
  have h : (Uᵀ)ᵀ * Uᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hu
  rw [← frobenius_transpose (A * U), transpose_mul, frobenius_left _ h, frobenius_transpose]

theorem matrix_small_inverse {E : Matrix (Fin n) (Fin n) ℝ} (h : ‖euclideanOperator E‖ < 1) :
    IsUnit (1 + E) ∧ ‖euclideanOperator (1 + E)⁻¹‖ ≤ (1 - ‖euclideanOperator E‖)⁻¹ := by
  let b := ‖euclideanOperator E‖
  have hb : 0 ≤ b := norm_nonneg _
  have h₀ : 0 < 1 - b := sub_pos.mpr h
  have hl (x : EuclideanSpace ℝ (Fin n)) :
      (1-b) * ‖x‖ ≤ ‖euclideanOperator (1+E) x‖ ∧
      ‖euclideanOperator (1+E) x‖ ≤ (1+b) * ‖x‖ := by
    have he : euclideanOperator (1+E) x = x + euclideanOperator E x := by
      change ((1+E).toEuclideanLin x) = _
      rw [map_add, LinearMap.add_apply]
      exact congrArg (· + euclideanOperator E x) (euclideanOperator_one x)
    rw [he]
    have h₁ : ‖euclideanOperator E x‖ ≤ b * ‖x‖ := (euclideanOperator E).le_opNorm x
    have h₂ := norm_sub_norm_le (x + euclideanOperator E x) x
    have h₃ := norm_sub_norm_le x (x + euclideanOperator E x)
    rw [add_sub_cancel_left] at h₂
    rw [sub_add_cancel_left, norm_neg] at h₃
    constructor <;> linarith
  have hd := (matrix_det_bounds h₀ (show 1-b ≤ 1+b by linarith) hl).1
  have hu := isUnit_iff_ne_zero.mpr (abs_pos.mp ((pow_pos h₀ n).trans_le hd))
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hu,
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h₀.le) (fun x => ?_)⟩
  rw [le_inv_mul_iff₀ h₀]
  apply (hl _).1.trans
  rw [← euclideanOperator_mul, Matrix.mul_nonsing_inv _ hu, euclideanOperator_one]

theorem matrix_estimates (A : Matrix (Fin n) (Fin n) ℝ) :
    (LinearMap.range A.toEuclideanLin)ᗮ = LinearMap.ker (Aᵀ).toEuclideanLin ∧
    (∀ e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ‖A‖ ^ 2 = ∑ j, ‖euclideanOperator A (e j)‖ ^ 2) ∧
    ‖euclideanOperator A‖ ≤ ‖A‖ ∧
    (∀ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 → ‖U * A‖ = ‖A‖ ∧ ‖A * U‖ = ‖A‖) ∧
    (‖euclideanOperator A‖ < 1 → IsUnit (1 + A) ∧
      ‖euclideanOperator (1 + A)⁻¹‖ ≤ (1 - ‖euclideanOperator A‖)⁻¹) :=
  ⟨matrix_orthogonal_range A, matrix_basis_sum A, opNorm_le_frobenius A,
    fun _ hu => ⟨frobenius_left A hu, frobenius_right A hu⟩, matrix_small_inverse⟩

end Curvature
