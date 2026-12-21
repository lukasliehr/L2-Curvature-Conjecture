import Curvature.Alignment.MatrixRoots.Basic

/-!
# The Sylvester operator on the symmetric subspace

In `st:fm096-1:matrix-roots` a single orthonormal eigenbasis of S
reduces the operator X ↦ SX + XS to multiplication by sums of
positive eigenvalues. The estimate uses the full Frobenius norm.
-/

open Filter Matrix Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Alignment.MatrixRoots
open Einstein (Mat Sym symm)
variable {n : ℕ} {S : Sym n}
set_option maxHeartbeats 450000

def basis (S : Sym n) := (isHermitian_iff_isSymm.mpr (symm S)).eigenvectorBasis
def eigen (S : Sym n) := (isHermitian_iff_isSymm.mpr (symm S)).eigenvalues

theorem eigen_pos (h : S ∈ cone n) (i : Fin n) : 0 < eigen S i :=
  (show S.val.PosDef from h).eigenvalues_pos i

theorem eigen_apply (S : Sym n) (i : Fin n) :
    euclideanOperator S.val (basis S i) = eigen S i • basis S i := by
  rw [euclideanOperator_apply,basis,(isHermitian_iff_isSymm.mpr (symm S)).mulVec_eigenvectorBasis]
  rfl

theorem op_add (A B : Mat n) (x : V n) :
    euclideanOperator (A+B) x = euclideanOperator A x + euclideanOperator B x := by
  change (A+B).toEuclideanLin x = _
  rw [map_add,LinearMap.add_apply]
  rfl

theorem selfAdjoint (S : Sym n) (x y : V n) :
    ⟪euclideanOperator S.val x,y⟫ = ⟪x,euclideanOperator S.val y⟫ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr (symm S))) x y

theorem sylvester_entry (S : Sym n) (X : Mat n) (i j : Fin n) :
    ⟪basis S i,euclideanOperator (S.val*X + X*S.val) (basis S j)⟫ =
      (eigen S i + eigen S j) * ⟪basis S i,euclideanOperator X (basis S j)⟫ := by
  rw [op_add,euclideanOperator_mul,euclideanOperator_mul,inner_add_right,
    ← selfAdjoint,eigen_apply,eigen_apply,map_smul,real_inner_smul_left,
    real_inner_smul_right,add_mul]

theorem norm_sq_basis (S : Sym n) (X : Mat n) :
    ‖X‖^2 = ∑ j, ∑ i, ⟪basis S i,euclideanOperator X (basis S j)⟫^2 := by
  rw [matrix_basis_sum X (basis S)]
  exact Finset.sum_congr rfl fun _ _ => ((basis S).sum_sq_inner_right _).symm

variable [NeZero n]

def least (S : Sym n) : ℝ := Finset.univ.inf' Finset.univ_nonempty (eigen S)

theorem least_pos (h : S ∈ cone n) : 0 < least S :=
  (Finset.lt_inf'_iff _).mpr fun i _ => eigen_pos h i

theorem least_le (S : Sym n) (i : Fin n) : least S ≤ eigen S i :=
  Finset.inf'_le _ (Finset.mem_univ _)

theorem sylvester_lower (h : S ∈ cone n) (X : Mat n) :
    2 * least S * ‖X‖ ≤ ‖S.val * X + X * S.val‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,norm_sq_basis S X,norm_sq_basis S (S.val * X + X * S.val),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sylvester_entry,mul_pow (eigen S i + eigen S j)]
  have hm : 0 ≤ 2 * least S := mul_nonneg (by norm_num) (least_pos h).le
  have he : 2 * least S ≤ eigen S i + eigen S j := by linarith [least_le S i,least_le S j]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm he 2) (sq_nonneg _)

end Curvature.Alignment.MatrixRoots
