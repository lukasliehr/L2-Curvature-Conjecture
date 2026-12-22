import Curvature.Optical.Bootstrap.Scalar.Acceleration.Lists

/-!
# Norms of the real curvature and product maps

The two matrices in `st:fd112-2:scalar` multiplying the scalar
components are orthogonal with squared norm two. Each row-column
contraction is controlled by Cauchy–Schwarz in the summed index.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Scalar

open Sharp (X)
open Sharp.Frame (ListSpace)
open Sobolev (Gradient axis)
open Massive.Correction.Bilinear (read read_apply norm_read)

local notation "V" => ListSpace 1
local notation "Y" => ListSpace 2
local notation "G" => Gradient 2 V

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private theorem gradient_sq (u : G) : ‖u‖^2 = ∑ i, ∑ j, (u i ![j])^2 := by
  rw [Sobolev.gradient_norm_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← norm_read,EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem matrix_sq (u : Y) : ‖u‖^2 = ∑ i, ∑ j, (u ![i,j])^2 := by
  rw [← pack_norm,gradient_sq]
  simp only [pack_apply]

theorem norm_rotation (v : X) : ‖rotation v‖ = √2 * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [matrix_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two,rotation_apply,Potential.component_apply,ScreenAlgebra.delta,Bel.Null.J]
  ring

theorem rotation_norm : ‖rotation‖ = √2 := by
  refine le_antisymm (rotation.opNorm_le_bound (Real.sqrt_nonneg _)
    fun v => (norm_rotation v).le) ?_
  simpa only [norm_rotation,Sobolev.norm_axis,mul_one] using
    rotation.le_opNorm (axis (0 : Fin 2))

theorem multiply_le : ‖multiply‖ ≤ 1 := by
  apply multiply.opNorm_le_bound₂ zero_le_one
  intro u v
  rw [one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [gradient_sq,mul_pow,matrix_sq,matrix_sq,
    Finset.sum_comm (f := fun i j => (v ![i,j])^2),Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [multiply_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem dilate_le : ‖dilate‖ ≤ 1 := by
  apply dilate.opNorm_le_bound₂ zero_le_one
  intro a u
  change ‖a Fin.elim0 • pack u‖ ≤ _
  rw [norm_smul,pack_norm,one_mul]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ _) (norm_nonneg _)

end Curvature.Optical.Bootstrap.Scalar
