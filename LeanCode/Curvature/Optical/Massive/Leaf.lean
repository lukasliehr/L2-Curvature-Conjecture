import Curvature.Optical.Massive.Leaf.Frame
import Curvature.Optical.Massive.Leaf.Density
import Curvature.Sharp.FrameComparison.Density

/-!
# Uniform small-slice estimates

Lemma 76.8 (`st:ff110-1:leaf`). The fixed leaf has comparison and
frame bounds with K = 4C₀, as well as the density derivative bound.
Keep the sharper constants for the two frame matrices and the two
densities. The same estimates hold on the constant family of a slice.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Massive.Small

open Sharp (X)
open Sharp.Frame (basis)
open Sobolev (axis classicalGradient)
open Heat.Plane (Mat)

variable {C₀ h η : ℝ} (D : Small C₀ h η)

theorem leaf_density : D.leaf.density := D.density

theorem frame_column (x : X) (j : Fin 2) : ‖D.e x j‖^2 ≤ 2 := by
  have hh := (D.bounds_two x (D.e x j)).1
  rw [D.ortho,if_pos rfl] at hh
  linarith

theorem frame_norm (x : X) : ‖D.frame x‖ ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [frobenius_norm_sq,Finset.sum_comm]
  have he (i j) : D.frame x i j = D.e x j i :=
    (Basis.dualBasis_apply _ _ _).trans (EuclideanSpace.basisFun_repr _ _ _ _)
  simp only [he,← EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  linarith only [D.frame_column x 0,D.frame_column x 1]

theorem inverseFrame_norm (x : X) : ‖D.inverseFrame x‖ ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  have he (j : Fin 2) : (∑ i, D.inverseFrame x i j ^ 2) = D.g x (basis j) (basis j) := by
    refine Eq.trans ?_ ((D.orthogonal x).squared (basis j)).symm
    exact Finset.sum_congr rfl fun i _ => by
      rw [D.inverseFrame_apply,← (D.orthogonal x).coord]
      rfl
  have hh (j : Fin 2) : D.g x (basis j) (basis j) ≤ 2 := by
    rw [show basis j = axis j by simp [basis,axis]]
    have hh := (D.bounds_two x (axis j)).2
    rwa [Sobolev.norm_axis,one_pow,mul_one] at hh
  rw [frobenius_norm_sq,Finset.sum_comm]
  simp only [he,Fin.sum_univ_two]
  linarith only [hh 0,hh 1]

theorem inverseFrame_derivative (x v : X) :
    fderiv ℝ D.inverseFrame x v =
      -(D.inverseFrame x * fderiv ℝ D.frame x v * D.inverseFrame x) := by
  have hd := DFunLike.congr_fun (fderiv_fun_mul'
    (D.inverseFrame_regular.differentiable (by simp) x)
    (D.frame_regular.differentiable (by simp) x)) v
  rw [funext D.inverse_frame,fderiv_const_apply,zero_apply] at hd
  change (0 : Mat) = D.inverseFrame x * fderiv ℝ D.frame x v +
      fderiv ℝ D.inverseFrame x v * D.frame x at hd
  have he := congrArg (· * D.inverseFrame x) hd
  rw [zero_mul,add_mul,mul_assoc _ (D.frame x),D.frame_inverse,mul_one] at he
  exact eq_neg_of_add_eq_zero_right he.symm

theorem inverseFrame_gradient (x : X) :
    ‖classicalGradient D.inverseFrame x‖ ≤ 4 * ‖classicalGradient D.frame x‖ := by
  apply gradient_mono (by norm_num)
  intro i
  erw [D.inverseFrame_derivative x (axis i),norm_neg]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (D.inverseFrame_norm x) (norm_nonneg _)))
    (D.inverseFrame_norm x) (norm_nonneg _) (by positivity)).trans_eq ?_
  exact (show ∀ x : ℝ, 2 * x * 2 = 4 * x by intro x; ring) _

theorem inverseFrame_L2 :
    eLpNorm (classicalGradient D.inverseFrame) 2 volume ≤ ENNReal.ofReal (4*(C₀*η)) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall D.inverseFrame_gradient) 2).trans
    (mul_le_mul_right D.frame_L2 _)

theorem inverseJ_bound (x : X) : (D.J x)⁻¹ ≤ 2 := by
  rw [inv_le_iff_one_le_mul₀ (D.J_pos x)]
  linarith only [(D.J_range x).1]

theorem inverseJ_gradient (x : X) :
    ‖classicalGradient (fun y => (D.J y)⁻¹) x‖ ≤ 4 * ‖classicalGradient D.J x‖ := by
  change ‖Sharp.Frame.gradient (fun y => (D.leaf.P.ρ y)⁻¹) x‖ ≤ _
  rw [D.leaf.inv_gradient,norm_smul,norm_neg,Real.norm_of_nonneg (sq_nonneg _)]
  have he : (D.leaf.P.ρ x)⁻¹ ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (inv_nonneg.mpr (D.J_pos x).le) (D.inverseJ_bound x) 2).trans_eq
      (by norm_num)
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem inverseJ_L2 :
    eLpNorm (classicalGradient (fun y => (D.J y)⁻¹)) 2 volume ≤ ENNReal.ofReal (8*(C₀*η)) := by
  rw [show 8*(C₀*η) = 4*(2*(C₀*η)) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall D.inverseJ_gradient) 2).trans
    (mul_le_mul_right D.J_L2 _)

theorem uniform :
    eLpNorm D.frame ⊤ volume ≤ 2 ∧ eLpNorm D.inverseFrame ⊤ volume ≤ 2 ∧
    eLpNorm D.J ⊤ volume ≤ 2 ∧ eLpNorm (fun x => (D.J x)⁻¹) ⊤ volume ≤ 2 ∧
    eLpNorm (classicalGradient D.frame) 2 volume ≤ ENNReal.ofReal (C₀*η) ∧
    eLpNorm (classicalGradient D.inverseFrame) 2 volume ≤ ENNReal.ofReal (4*(C₀*η)) ∧
    eLpNorm (classicalGradient D.J) 2 volume ≤ ENNReal.ofReal (2*(C₀*η)) ∧
    eLpNorm (classicalGradient (fun x => (D.J x)⁻¹)) 2 volume ≤ ENNReal.ofReal (8*(C₀*η)) := by
  have he : ENNReal.ofReal 2 = 2 := by norm_num
  refine ⟨?_,?_,?_,?_,D.frame_L2,D.inverseFrame_L2,D.J_L2,D.inverseJ_L2⟩
  · exact (eLpNormEssSup_le_of_ae_bound (.of_forall D.frame_norm)).trans_eq he
  · exact (eLpNormEssSup_le_of_ae_bound (.of_forall D.inverseFrame_norm)).trans_eq he
  · exact (eLpNormEssSup_le_of_ae_bound (.of_forall fun x =>
      (Real.norm_of_nonneg (D.J_pos x).le).trans_le (D.J_range x).2)).trans_eq he
  exact (eLpNormEssSup_le_of_ae_bound (.of_forall fun x =>
    (Real.norm_of_nonneg (inv_nonneg.mpr (D.J_pos x).le)).trans_le
      (D.inverseJ_bound x))).trans_eq he

end Curvature.Optical.Massive.Small
