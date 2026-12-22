import Curvature.Optical.Massive.Leaf.Comparison

/-!
# Variation of the cut area density

For `st:ff110-1:leaf`, the differential of the two-dimensional
determinant pairs the increment with the cofactor matrix. The latter
has the Frobenius norm of the original matrix.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Heat.Plane (Mat)
open Sobolev (axis classicalGradient)

private def cofactor (A : Mat) : Mat := !![A 1 1,-A 1 0;-A 0 1,A 0 0]

private theorem cofactor_le (A B : Mat) :
    |B 0 0 * A 1 1 + A 0 0 * B 1 1 - (B 0 1 * A 1 0 + A 0 1 * B 1 0)| ≤ ‖A‖ * ‖B‖ := by
  let f (i : Fin 2 × Fin 2) := cofactor A i.1 i.2
  let g (i : Fin 2 × Fin 2) := B i.1 i.2
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,frobenius_norm_sq,frobenius_norm_sq]
  simp only [Fintype.sum_prod_type,f,g,cofactor,Fin.sum_univ_two,Matrix.of_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,neg_sq] at hh ⊢
  convert hh using 1 <;> ring

private def entry (i j : Fin 2) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun A := A i j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

private theorem det_derivative {F : X → Mat} {x : X} (h : DifferentiableAt ℝ F x) (v : X) :
    let A := F x
    let B := fderiv ℝ F x v
    fderiv ℝ (fun y => (F y).det) x v =
      B 0 0 * A 1 1 + A 0 0 * B 1 1 - (B 0 1 * A 1 0 + A 0 1 * B 1 0) := by
  have hd (i j) : HasFDerivAt (fun y => F y i j) ((entry i j).comp (fderiv ℝ F x)) x :=
    (entry i j).hasFDerivAt.comp x h.hasFDerivAt
  have hi (i j) := (hd i j).differentiableAt
  have hh (i j k l : Fin 2) : DifferentiableAt ℝ (fun y => F y i j * F y k l) x :=
    (hi i j).mul (hi k l)
  simp only [Matrix.det_fin_two]
  rw [fderiv_fun_sub (hh 0 0 1 1) (hh 0 1 1 0),
    fderiv_fun_mul (hi 0 0) (hi 1 1),fderiv_fun_mul (hi 0 1) (hi 1 0)]
  have he (i j) : fderiv ℝ (fun y => F y i j) x v = fderiv ℝ F x v i j := by
    rw [(hd i j).fderiv]
    rfl
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,he]
  ring

theorem gradient_mono {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → E} {g : X → F}
    {x : X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖fderiv ℝ f x (axis i)‖ ≤ c * ‖fderiv ℝ g x (axis i)‖) :
    ‖classicalGradient f x‖ ≤ c * ‖classicalGradient g x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq (mul_pow _ _ _)

namespace Small

variable {C₀ h η : ℝ} (D : Small C₀ h η)

theorem J_smooth : ContDiff ℝ ∞ D.J := D.plane.density_smooth

theorem J_pos (x : X) : 0 < D.J x := D.plane.density_pos x

theorem J_sq (x : X) : D.J x ^ 2 = (D.matrix x).det := D.plane.density_sq x

theorem J_derivative (x v : X) :
    2 * D.J x * fderiv ℝ D.J x v = fderiv ℝ (fun y => (D.matrix y).det) x v := by
  have he : (fun y => (D.matrix y).det) = fun y => D.J y * D.J y :=
    funext fun y => (D.J_sq y).symm.trans (sq _)
  have hd := D.J_smooth.differentiable (by simp) x
  rw [he,fderiv_fun_mul hd hd,add_apply,smul_apply,smul_eq_mul]
  ring

theorem J_differential (x v : X) : ‖fderiv ℝ D.J x v‖ ≤ 2 * ‖fderiv ℝ D.matrix x v‖ := by
  have ht : 1 ≤ 2 * D.J x := by linarith only [(D.J_range x).1]
  rw [Real.norm_eq_abs]
  refine (le_mul_of_one_le_left (abs_nonneg _) ht).trans ?_
  rw [← abs_of_pos (show 0 < 2 * D.J x by have := D.J_pos x; positivity),← abs_mul,
    D.J_derivative,det_derivative (D.matrix_regular.differentiable (by simp) x)]
  exact (cofactor_le _ _).trans (mul_le_mul_of_nonneg_right (D.matrix_norm x) (norm_nonneg _))

theorem J_gradient (x : X) :
    ‖classicalGradient D.J x‖ ≤ 2 * ‖classicalGradient D.matrix x‖ :=
  gradient_mono (by norm_num) fun _ => D.J_differential x _

theorem J_L2 : eLpNorm (classicalGradient D.J) 2 volume ≤ ENNReal.ofReal (2*(C₀*η)) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall D.J_gradient) 2).trans
    (mul_le_mul_right D.metric_L2 _)

theorem density : Sharp.Frame.densityBound D.sharpPlane := by
  have hh := mul_le_mul_of_nonneg_left D.bounds.size.2 D.positive.le
  exact D.J_L2.trans (ENNReal.ofReal_le_ofReal (by linarith only [hh,D.positive]))

end Small
end Curvature.Optical.Massive
