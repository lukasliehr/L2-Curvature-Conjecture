import Curvature.Optical.Massive.Leaf
import Curvature.Optical.Massive.Blocks.Plane
import Curvature.Initial.EntireGraph.Basic

/-!
# Size of the frame defect and connection term

These bounds keep the factor `h+η` through the frame derivative and
the L⁴ estimate on the rotation. In particular no positive lower
bound on that parameter is required.
-/

open Filter MeasureTheory Module
open scoped ENNReal ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Massive.Graph.Perturbation

open Sharp (X)
open Heat.Plane (Mat)
open Sobolev (axis classicalGradient)

variable {C₀ h η : ℝ} (P : Small C₀ h η)

include P in
theorem nonneg : 0 ≤ h + η := add_nonneg P.bounds.ray.1 P.bounds.size.1

theorem frame_close (x : X) : ‖P.frame x - 1‖ ≤ C₀ * (h + η) := by
  have he : eLpNorm (fun y => P.frame y - 1) ⊤ volume ≤ ENNReal.ofReal (C₀ * (h+η)) :=
    le_trans le_add_self P.bounds.close
  rw [← Sobolev.continuous_sup_eq_eLpNorm (f := fun y => P.frame y - 1)
    (P.frame_regular.continuous.sub continuous_const)] at he
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg P.positive.le (nonneg P))).mp
  rw [ofReal_norm]
  exact (le_iSup (fun y => ‖P.frame y - 1‖ₑ) x).trans he

theorem entry_le (A : Mat) (i j : Fin 2) : |A i j| ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun b => A i b ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, A a b ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ i))

theorem frame_apply (i j : Fin 2) (x : X) :
    P.frame x j i = P.e x i j :=
  (Basis.dualBasis_apply _ _ _).trans (EuclideanSpace.basisFun_repr _ _ _ _)

theorem frame_error (i j : Fin 2) (x : X) :
    |P.e x i j - (axis i) j| ≤ C₀ * (h+η) := by
  have he := (entry_le (P.frame x - 1) j i).trans (frame_close P x)
  simpa [Matrix.sub_apply, frame_apply, axis, Matrix.one_apply, eq_comm] using he

private def entry (i j : Fin 2) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun A := A j i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem entry_gradient (i j : Fin 2) (x : X) :
    ‖fderiv ℝ (fun y => P.e y i j - (axis i) j) x‖ ≤ ‖classicalGradient P.frame x‖ := by
  rw [← Initial.EntireGraph.norm_gradient, ← one_mul ‖classicalGradient P.frame x‖]
  refine gradient_mono zero_le_one fun k => ?_
  have hd : HasFDerivAt (fun y => P.e y i j - (axis i) j)
      ((entry i j).comp (fderiv ℝ P.frame x)) x := by
    simp_rw [← frame_apply P i j]
    exact ((entry i j).hasFDerivAt.comp x
      (P.frame_regular.differentiable (by simp) x).hasFDerivAt).sub_const _
  rw [hd.fderiv, one_mul, Real.norm_eq_abs]
  exact entry_le _ j i

theorem frame_derivative (i j : Fin 2) :
    eLpNorm (fderiv ℝ (fun y => P.e y i j - (axis i) j)) 2 volume ≤
      ENNReal.ofReal (C₀ * (h+η)) :=
  (eLpNorm_mono (entry_gradient P i j)).trans
    (P.frame_L2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left P.bounds.ray.1) P.positive.le)))

theorem spin_bound (i : Fin 2) :
    eLpNorm (fun x => spin P.toPlane x i) 4 volume ≤ ENNReal.ofReal (2 * (C₀ * (h+η))) := by
  have he (x : X) : ‖spin P.toPlane x i‖ ≤ 2 * ‖P.Γ x‖ := by
    rw [P.spin_eq, P.rotation_inner, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_of_sq_le_sq ((P.frame_column x i).trans (by norm_num)) (by norm_num)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) 4).trans
    (mul_le_mul_right (P.rotation_L4.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left P.bounds.ray.1) P.positive.le))) _)

end Curvature.Optical.Massive.Graph.Perturbation
