import Curvature.Optical.Massive.Setting.Basic
import Curvature.Sobolev.Embedding
import Curvature.Optical.ParallelFrame.Evolution

/-!
# The two ellipticity constants of a small slice

For `st:ff110-1:leaf`, the continuous metric defect attains no
values above its essential supremum. The tight comparison constant
is used for the density and frame estimates. The larger one will
serve simultaneously for all the sharp leaf bounds.
-/

open Filter MeasureTheory Module Set Matrix
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (basis)
open Heat.Plane (Mat Comparable)
open Sobolev (axis classicalGradient)

namespace Plane

variable (P : Plane)

theorem matrix_regular : ContDiff ℝ ∞ P.matrix :=
  ParallelFrame.ofMatrix.contDiff.comp
    (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      (P.smooth.clm_apply (contDiff_const (c := axis i))).clm_apply (contDiff_const (c := axis j)))

theorem frame_regular : ContDiff ℝ ∞ P.frame := by
  have he : ContDiff ℝ ∞ (fun x i j => P.frame x i j) := by
    simp only [frame,Tensor.transition_apply]
    exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      (basis.dualBasis i).toContinuousLinearMap.contDiff.comp (P.regular j)
  exact ParallelFrame.ofMatrix.contDiff.comp he

theorem orthogonal (x : X) : Observer.OrthoFrame (P.g x).toBilinForm (P.e x) :=
  P.ortho x

theorem inverseFrame_apply (x : X) (i j : Fin 2) :
    P.inverseFrame x i j = P.g x (basis j) (P.e x i) :=
  (Basis.dualBasis_apply _ _ _).trans ((P.orthogonal x).coord _ _).symm

theorem inverseFrame_regular : ContDiff ℝ ∞ P.inverseFrame := by
  have he : ContDiff ℝ ∞ (fun x i j => P.inverseFrame x i j) := by
    simp only [P.inverseFrame_apply]
    exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      (P.smooth.clm_apply contDiff_const).clm_apply (P.regular i)
  exact ParallelFrame.ofMatrix.contDiff.comp he

theorem inverse_frame (x : X) : P.inverseFrame x * P.frame x = 1 :=
  (Tensor.transition_inv (P.e x) basis).1

theorem frame_inverse (x : X) : P.frame x * P.inverseFrame x = 1 :=
  (Tensor.transition_inv (P.e x) basis).2

theorem inverseFrame_eq (x : X) : P.inverseFrame x = (P.frame x)⁻¹ :=
  (Matrix.inv_eq_left_inv (P.inverse_frame x)).symm

theorem quadratic (x v : X) : v.ofLp ⬝ᵥ P.matrix x *ᵥ v.ofLp = P.g x v v := by
  calc
    _ = P.g x (∑ i, v i • axis i) (∑ j, v j • axis j) := by
      simp only [matrix,Matrix.of_apply,dotProduct,Matrix.mulVec,map_sum,map_smul,
        _root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Sobolev.sum_coord_axis]

end Plane

namespace Small

variable {C₀ h η : ℝ} (D : Small C₀ h η)

include D in
theorem positive : 0 < C₀ := zero_lt_one.trans_le D.bounds.one

include D in
theorem small_le : C₀ * (h+η) ≤ 1/2 := by
  refine (mul_le_mul_of_nonneg_left D.small D.positive.le).trans_eq ?_
  have := D.positive
  field_simp

theorem matrix_close (x : X) : ‖D.matrix x - 1‖ ≤ 1/2 := by
  have he : eLpNorm (fun y => D.matrix y - 1) ⊤ volume ≤ ENNReal.ofReal (C₀ * (h+η)) :=
    le_trans le_self_add D.bounds.close
  rw [← Sobolev.continuous_sup_eq_eLpNorm (f := fun y => D.matrix y - 1)
    (D.matrix_regular.continuous.sub continuous_const)] at he
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/2)).mp
  rw [ofReal_norm]
  exact (le_iSup (fun y => ‖D.matrix y - 1‖ₑ) x).trans
    (he.trans (ENNReal.ofReal_le_ofReal D.small_le))

theorem matrix_norm (x : X) : ‖D.matrix x‖ ≤ 2 := by
  have h₁ : ‖(1 : Mat)‖ ≤ 3/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [frobenius_norm_sq]
    norm_num [Fin.sum_univ_two,Matrix.one_apply]
  exact (norm_le_norm_sub_add (D.matrix x) (1 : Mat)).trans
    ((add_le_add (D.matrix_close x) h₁).trans_eq (by ring))

theorem quadratic_close (x v : X) : |D.g x v v - ‖v‖^2| ≤ (1/2) * ‖v‖^2 := by
  have he : D.g x v v - ‖v‖^2 = ⟪v,euclideanOperator (D.matrix x - 1) v⟫_ℝ := by
    change _ = ⟪v,(D.matrix x - 1).toEuclideanLin v⟫_ℝ
    rw [← matrix_form_inner,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,D.quadratic]
    have hh := matrix_form_inner (1 : Mat) v
    rw [Matrix.one_mulVec] at hh
    change _ = ⟪v,euclideanOperator (1 : Mat) v⟫_ℝ at hh
    rw [euclideanOperator_one,real_inner_self_eq_norm_sq] at hh
    rw [hh]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hh := (euclideanOperator (D.matrix x - 1)).le_of_opNorm_le
    ((opNorm_le_frobenius _).trans (D.matrix_close x)) v
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)

theorem bounds_two (x v : X) :
    (2:ℝ)⁻¹ * ‖v‖^2 ≤ D.g x v v ∧ D.g x v v ≤ 2 * ‖v‖^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (D.quadratic_close x v)
  constructor <;> linarith only [hl,hu,sq_nonneg ‖v‖]

def plane : Comparable 2 where
  one_le := by norm_num
  g := D.g
  smooth := D.smooth
  symm := D.metric.symm
  bounds := D.bounds_two

theorem J_range (x : X) : 1/2 ≤ D.J x ∧ D.J x ≤ 2 := by
  rw [one_div]
  exact D.plane.density x

theorem bounds_sharp (x v : X) :
    (4*C₀)⁻¹ * ‖v‖^2 ≤ D.g x v v ∧ D.g x v v ≤ (4*C₀) * ‖v‖^2 := by
  have hc : 2 ≤ 4*C₀ := by linarith only [D.bounds.one]
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hc
  rw [one_div,one_div] at hi
  exact ⟨(mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans (D.bounds_two x v).1,
    (D.bounds_two x v).2.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

def sharpPlane : Comparable (4*C₀) where
  one_le := by linarith only [D.bounds.one]
  g := D.g
  smooth := D.smooth
  symm := D.metric.symm
  bounds := D.bounds_sharp

theorem metric_L2 : eLpNorm (classicalGradient D.matrix) 2 volume ≤ ENNReal.ofReal (C₀*η) :=
  le_trans (le_trans (le_trans (le_trans le_self_add le_self_add) le_self_add) le_self_add)
    D.bounds.derivative

theorem frame_L2 : eLpNorm (classicalGradient D.frame) 2 volume ≤ ENNReal.ofReal (C₀*η) :=
  le_trans (le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) le_self_add)
    D.bounds.derivative

theorem rotation_L4 : eLpNorm D.Γ 4 volume ≤ ENNReal.ofReal (C₀*η) :=
  le_trans (le_trans le_add_self le_self_add) D.bounds.derivative

end Small
end Curvature.Optical.Massive
