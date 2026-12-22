import Curvature.Exterior.Buffered
import Curvature.Calculus.MatrixBounds

/-!
# Frobenius estimate for the metric of a graph

For `st:fd094-1:graph-domain`, evaluate a linear form on the three
graph tangents and sum its squares. Applying this bound in the two
slots separately keeps the exact factor 1 + |p|² for the error.
-/

open Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphBounds

open Einstein (X Mat SpatialVector eta)
open RicciCoordinates (form form_axis)
open Parabolic.Graph (form_sub)
open Sobolev (axis)

def tangent (p : SpatialVector) (i : Fin 3) : X := axis i.succ + p i • axis 0

private theorem axis_entry (G : Mat 4) (i j : Fin 4) :
    form G (axis i) (axis j) = G i j := form_axis G i j

def induced (G : Mat 4) (p : SpatialVector) : Mat 3 :=
  Matrix.of fun i j => form G (tangent p i) (tangent p j)

theorem one_slot (p : SpatialVector) (L : X →L[ℝ] ℝ) :
    ∑ i, (L (tangent p i))^2 ≤ (1+‖p‖^2) * ∑ k, (L (axis k))^2 := by
  let z : SpatialVector := WithLp.toLp 2 fun i : Fin 3 => L (axis i.succ)
  let a := L (axis 0)
  have he : (∑ i, (L (tangent p i))^2) = ‖z + a • p‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [tangent,map_add,map_smul,smul_eq_mul,PiLp.add_apply,PiLp.smul_apply]
      change (z i + p i * a)^2 = (z i + a * p i)^2
      rw [mul_comm (p i)]
  have hs : (∑ k, (L (axis k))^2) = a^2 + ‖z‖^2 := by
    rw [Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  rw [he,hs]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z (a • p)) 2).trans ?_
  rw [norm_smul,Real.norm_eq_abs,← sq_abs a]
  nlinarith only [sq_nonneg (|a| - ‖z‖*‖p‖)]

theorem induced_le (G : Mat 4) (p : SpatialVector) :
    ‖induced G p‖ ≤ (1+‖p‖^2)*‖G‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [frobenius_norm_sq,mul_pow,frobenius_norm_sq]
  simp only [induced,Matrix.of_apply]
  refine le_trans (Finset.sum_le_sum fun i _ => one_slot p (form G (tangent p i))) ?_
  rw [← Finset.mul_sum,sq (1+‖p‖^2),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_comm]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [ContinuousLinearMap.flip_apply,axis_entry] using
      one_slot p ((form G).flip (axis i))

theorem flat (p : SpatialVector) :
    induced eta.val p = 1 - Matrix.vecMulVec p.ofLp p.ofLp := by
  ext i j
  simp only [induced,Matrix.of_apply,tangent,map_add,map_smul,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul,axis_entry,Matrix.sub_apply,Matrix.vecMulVec_apply]
  simp [eta,Einstein.symmetric,Matrix.diagonal_apply,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero j)]
  ring

theorem outer_norm (p : SpatialVector) :
    ‖Matrix.vecMulVec p.ofLp p.ofLp‖ = ‖p‖^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  rw [frobenius_norm_sq,EuclideanSpace.real_norm_sq_eq,sq (∑ i, (p i)^2),Finset.sum_mul]
  simp only [Matrix.vecMulVec_apply,mul_pow,Finset.mul_sum]

theorem deviation (G : Mat 4) (p : SpatialVector) :
    ‖induced G p - 1‖ ≤ ‖p‖^2 + (1+‖p‖^2)*‖G-eta.val‖ := by
  have he : induced (G-eta.val) p = induced G p - induced eta.val p := by
    ext i j
    exact form_sub G eta.val (tangent p i) (tangent p j)
  have h := induced_le (G-eta.val) p
  rw [he] at h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (induced eta.val p) _).trans ?_
  rw [flat,sub_right_comm,sub_self,zero_sub,norm_neg,outer_norm,add_comm]
  exact add_le_add le_rfl (by rwa [flat] at h)

end Curvature.Exterior.GraphBounds
