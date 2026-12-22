import Curvature.Analysis.MatrixEstimates
import Curvature.Geometry.TwoScreen

/-!
# Two-dimensional trace and matrix bounds

Lemma 73.6 (`st:fm098-1:screen-matrix-bounds`). The screen components
are taken in an orthonormal basis. The matrix norm is Frobenius and
the column norm is Euclidean, including for a nonsymmetric matrix.
-/

open scoped Matrix.Norms.Frobenius

namespace Curvature.Optical.TwoScreen

theorem frobenius_split (H : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖H‖ ^ 2 = 1/2 * H.trace ^ 2 + ‖H - ((2:ℝ)⁻¹ * H.trace) • (1 : Matrix _ _ ℝ)‖ ^ 2 := by
  simp only [frobenius_norm_sq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  exact norm_identity H

theorem screen_matrix_bounds (H : Matrix (Fin 2) (Fin 2) ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖euclideanOperator H w‖ ≤ ‖H‖ * ‖w‖ ∧
    |H.trace| ≤ Real.sqrt 2 * ‖H‖ ∧
    ‖H - ((2:ℝ)⁻¹ * H.trace) • (1 : Matrix _ _ ℝ)‖ ≤ ‖H‖ := by
  refine ⟨((euclideanOperator H).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (opNorm_le_frobenius H) (norm_nonneg _)),
    le_of_sq_le_sq ?_ (by positivity), le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  · rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num), frobenius_split]
    nlinarith [sq_nonneg ‖H - ((2:ℝ)⁻¹ * H.trace) • (1 : Matrix _ _ ℝ)‖]
  · rw [frobenius_split H]
    exact le_add_of_nonneg_left (by positivity)

end Curvature.Optical.TwoScreen
