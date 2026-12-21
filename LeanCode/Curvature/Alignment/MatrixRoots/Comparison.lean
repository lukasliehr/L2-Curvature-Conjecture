import Curvature.Alignment.MatrixRoots.Sylvester

/-!
# Sharp operator-norm comparison near the identity

For `st:fm096-1:matrix-roots` write S for the positive root.
The lower bound on G gives S ≥ I/2, hence G + S ≥ I. Apply
this to the difference of the inverse root and the identity.
-/

open Filter Matrix Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Alignment.MatrixRoots
open Einstein (Mat Sym symm)
variable {n : ℕ} {S G : Sym n} {M : ℝ}
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

theorem root_eigen_lower (h : G ∈ interval n (1/2) M) (i : Fin n) :
    1/2 ≤ eigen (root G) i := by
  have hp := subset_cone _ (by norm_num : (0:ℝ) < 1/2) h
  have hh := root_pos hp
  have hn := (h (basis (root G) i)).1
  have he : euclideanOperator G.val (basis (root G) i) =
      eigen (root G) i • eigen (root G) i • basis (root G) i := by
    conv_lhs => arg 1; rw [← root_sq hp,sq]
    rw [euclideanOperator_mul,eigen_apply,map_smul,eigen_apply]
  rw [matrix_form_inner] at hn
  change _ ≤ ⟪basis (root G) i,euclideanOperator G.val (basis (root G) i)⟫ at hn
  rw [he,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    (basis (root G)).norm_eq_one,one_pow,mul_one,mul_one] at hn
  nlinarith [eigen_pos hh i]

theorem root_lower (h : G ∈ interval n (1/2) M) (x : V n) :
    (1/2:ℝ)*‖x‖^2 ≤ ⟪x,euclideanOperator (root G).val x⟫ := by
  let e := basis (root G)
  have he : ‖x‖^2 = ∑ i, ⟪e i,x⟫^2 := (e.sum_sq_inner_right x).symm
  have hm := matrix_eigen_sum (root G).val e (eigen (root G))
    (isHermitian_iff_isSymm.mpr (symm (root G))).mulVec_eigenvectorBasis x
  rw [matrix_form_inner] at hm
  rw [he,Finset.mul_sum]
  refine le_trans ?_ hm.ge
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (root_eigen_lower h i) (sq_nonneg _)

theorem coercive (h : G ∈ interval n (1/2) M) (x : V n) :
    ‖x‖ ≤ ‖euclideanOperator (G.val + (root G).val) x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  refine le_trans ?_ ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  have hg := (h x).1
  rw [matrix_form_inner] at hg
  change _ ≤ ⟪x,euclideanOperator G.val x⟫ at hg
  rw [op_add,inner_add_right]
  linarith [root_lower h x]

private theorem factor (h : G ∈ cone n) :
    (G.val + (root G).val) * (invRoot G - 1) = -(G.val - 1) := by
  have hu := isUnit_iff_ne_zero.mpr (show (root G).val.PosDef from root_pos h).det_pos.ne'
  have he : G.val * invRoot G = (root G).val := by
    rw [← root_sq h,sq,Matrix.mul_assoc,invRoot,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
  rw [mul_sub,add_mul,he,invRoot,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
  abel

theorem inverse_root_estimate (h : G ∈ interval n (1/2) M) :
    ‖euclideanOperator (invRoot G - 1)‖ ≤ ‖euclideanOperator (G.val - 1)‖ := by
  have hp := subset_cone _ (by norm_num : (0:ℝ) < 1/2) h
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  refine (coercive h (euclideanOperator (invRoot G - 1) x)).trans ?_
  rw [← euclideanOperator_mul,factor hp]
  have he : euclideanOperator (-(G.val - 1)) x = -euclideanOperator (G.val - 1) x := by
    change (-(G.val-1)).toEuclideanLin x = _
    rw [map_neg,LinearMap.neg_apply]
    rfl
  rw [he,norm_neg]
  exact (euclideanOperator _).le_opNorm x

end Curvature.Alignment.MatrixRoots
