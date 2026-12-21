import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Euclidean array length and operator norm

Lemma 27.62 (`st:fd029-7:array-norm`). Sum the rowwise Cauchy–Schwarz
inequalities. The matrix may be rectangular and the square sum counts
all entries.
-/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein

variable {p q : ℕ}

theorem array_norm_sq (A : Matrix (Fin p) (Fin q) ℝ) (v : EuclideanSpace ℝ (Fin q)) :
    ‖toLpLin 2 2 A v‖^2 ≤ (∑ i, ∑ j, (A i j)^2) * ‖v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) v.ofLp

theorem array_norm (A : Matrix (Fin p) (Fin q) ℝ) (v : EuclideanSpace ℝ (Fin q)) :
    ‖toLpLin 2 2 A v‖ ≤ Real.sqrt (∑ i, ∑ j, (A i j)^2) * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact array_norm_sq A v

theorem operator_le_array (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, (A i j)^2) := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (array_norm A)

end Curvature.Einstein
