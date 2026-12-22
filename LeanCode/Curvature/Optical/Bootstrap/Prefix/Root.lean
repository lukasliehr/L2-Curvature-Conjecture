import Curvature.Alignment.MatrixRoots
import Curvature.Optical.ParallelFrame.Coordinate.Matrices

/-!
# The prescribed cap frame

Use the positive inverse square root in the Cartesian parameter
basis. This determines a smooth orthonormal pair with positive frame
determinant, for any of the comparable planes in the prefix.
-/

open Filter MeasureTheory Set Module Matrix
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap.Root

open Alignment.MatrixRoots (cone subset_cone root root_pos root_sq invRoot invRoot_pos)
open Heat.Plane (Comparable Mat)
open Sharp (X)
open Sharp.Frame (basis Basis₂)
open Einstein (symmetric)

variable {K : ℝ} (P : Comparable K)

def gram (x : X) := symmetric (P.matrix x) (P.matrix_symm x)

theorem positive (x : X) : gram P x ∈ cone 2 := by
  apply subset_cone 2 (inv_pos.mpr P.pos) (M := K)
  intro v
  change _ ≤ v.ofLp ⬝ᵥ P.matrix x *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ P.matrix x *ᵥ v.ofLp ≤ _
  rw [P.quadratic]
  exact P.bounds _ _

def matrix (x : X) := invRoot (gram P x)

theorem matrix_pos (x : X) : (matrix P x).PosDef := invRoot_pos (positive P x)

theorem matrix_symm (x : X) : (matrix P x)ᵀ = matrix P x :=
  isHermitian_iff_isSymm.mp (matrix_pos P x).isHermitian

open scoped MatrixOrder in
theorem matrix_eq (x : X) : matrix P x = CFC.sqrt (P.matrix x)⁻¹ :=
  Alignment.MatrixRoots.invRoot_eq (positive P x)

theorem smooth_matrix : ContDiff ℝ ∞ (matrix P) := by
  have hh := (Alignment.MatrixRoots.field_smooth (U := Set.univ)
    (ParallelFrame.matrix_regular P).contDiffOn (fun x _ => (positive P x :
      (P.matrix x).PosDef))).2
  exact contDiffOn_univ.mp (hh.congr fun x _ => matrix_eq P x)

def map (x : X) : X ≃ₗ[ℝ] X := by
  let R := matrix P x
  have hu := isUnit_iff_ne_zero.mpr (matrix_pos P x).det_pos.ne'
  exact LinearEquiv.ofLinear R.toEuclideanLin (R⁻¹).toEuclideanLin
    (by
      ext1 v
      change WithLp.toLp 2 (R *ᵥ (R⁻¹ *ᵥ v.ofLp)) = v
      rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,one_mulVec])
    (by
      ext1 v
      change WithLp.toLp 2 (R⁻¹ *ᵥ (R *ᵥ v.ofLp)) = v
      rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,one_mulVec])

def frame (x : X) : Basis₂ := basis.map (map P x)

theorem entries (x : X) (i j : Fin 2) : frame P x i j = matrix P x j i := by
  rw [frame,Basis.map_apply]
  change ((matrix P x) *ᵥ (basis i).ofLp) j = _
  simp [basis,EuclideanSpace.basisFun_apply,mulVec,dotProduct,mul_ite]

theorem smooth (i : Fin 2) : ContDiff ℝ ∞ (fun x => frame P x i) := by
  apply (contDiff_piLp 2).mpr
  intro j
  simp_rw [entries]
  let L : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun A := A j i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact L.contDiff.comp (smooth_matrix P)

theorem frame_gram (x : X) : (matrix P x)ᵀ * P.matrix x * matrix P x = 1 := by
  let R := (root (gram P x)).val
  have hR : R.PosDef := root_pos (positive P x)
  have he : R^2 = P.matrix x := root_sq (positive P x)
  rw [matrix_symm,← he]
  change R⁻¹ * R^2 * R⁻¹ = 1
  have hu := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  rw [sq,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul,Matrix.mul_nonsing_inv _ hu]

theorem ortho (x : X) (i j : Fin 2) :
    P.g x (frame P x i) (frame P x j) = if i = j then 1 else 0 := by
  rw [← Matrix.one_apply,← frame_gram P x]
  conv_lhs => rw [← Sobolev.sum_coord_axis (frame P x i),← Sobolev.sum_coord_axis (frame P x j)]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,entries,
    Matrix.mul_apply,transpose_apply,Finset.sum_mul,Finset.mul_sum,Comparable.matrix,Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem transition (x : X) : Tensor.transition (frame P x) basis = matrix P x := by
  ext i j
  rw [Tensor.transition_apply,Basis.dualBasis_apply]
  simp only [basis,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
  exact entries P x j i

theorem determinant (x : X) : 0 < (Tensor.transition (frame P x) basis).det := by
  rw [transition]
  exact (matrix_pos P x).det_pos

end Curvature.Optical.Bootstrap.Root
