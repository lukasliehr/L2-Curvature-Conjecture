import Curvature.Initial.SlotProjection.Forms
import Curvature.Initial.PacketInput
import Curvature.Initial.CapTests

/-!
# An oriented skew contraction for two separated directions

Project the opposite center off the chosen center, and rotate in
their span. Orthogonality controls the operator norm independently
of how close the centers are.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FarSkew
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input)
open DiagonalCaps (Geometry Caps Side)
open RicciCoordinates (Mat)
open CapTests (Z q Transverse)
open Sobolev (axis classicalGradient)
open Bounds (Φ deviation)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))
variable {P : Parameters} {ε η : ℝ} {w ν : Sphere}

def wedge (c e : Space) : Mat 3 :=
  Matrix.of fun i j => e i * c j - c i * e j

theorem skew (c e : Space) : (wedge c e)ᵀ = -wedge c e := by
  ext i j
  simp only [wedge,transpose_apply,Matrix.of_apply,Matrix.neg_apply]
  ring

theorem wedge_apply (c e x : Space) :
    euclideanOperator (wedge c e) x = ⟪x,c⟫ • e - ⟪x,e⟫ • c := by
  refine PiLp.ext fun i => ?_
  simp only [euclideanOperator_apply,Matrix.mulVec,dotProduct,wedge,Matrix.of_apply,
    PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem orthogonal (c e x : Space) :
    ⟪x,euclideanOperator (wedge c e) x⟫ = 0 := by
  rw [wedge_apply,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem norm_wedge {c e : Space} (hc : ‖c‖ = 1) (he : ‖e‖ = 1) (hp : ⟪c,e⟫ = 0) :
    ‖euclideanOperator (wedge c e)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have hi := abs_real_inner_le_norm (x - ⟪x,c⟫ • c) e
  rw [inner_sub_left,real_inner_smul_left,hp,mul_zero,sub_zero,he,mul_one] at hi
  have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [SlotProjection.norm_projection_sq hc] at hh
  rw [one_mul,wedge_apply]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm c e,hp,
    norm_smul,norm_smul,hc,he,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [hh]

theorem project_length (c z : Sphere) :
    ‖z.val - ⟪z.val,c.val⟫ • c.val‖ = dist c z * ‖c.val + z.val‖ / 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [SlotProjection.norm_projection_sq (norm_eq_of_mem_sphere c),sq_abs,Subtype.dist_eq,
    dist_eq_norm,div_pow,mul_pow,norm_sub_sq_real,norm_add_sq_real,
    norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,real_inner_comm c.val z.val]
  ring

theorem axis_exists (c z : Sphere) (hη : 0 < η) (hd : η ≤ ‖c.val + z.val‖)
    (hp : 0 < dist c z) :
    ∃ e : Space, ‖e‖ = 1 ∧ ⟪c.val,e⟫ = 0 ∧
      η * dist c z / 2 ≤ ⟪z.val - c.val,e⟫ := by
  let p := z.val - ⟪z.val,c.val⟫ • c.val
  have h₁ : η * dist c z / 2 ≤ ‖p‖ := by
    unfold p
    rw [project_length,mul_comm η]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hp.le) (by norm_num)
  have hn := lt_of_lt_of_le (by positivity) h₁
  have he : ⟪c.val,p⟫ = 0 := by
    unfold p
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,real_inner_comm c.val z.val]
    ring
  refine ⟨‖p‖⁻¹ • p,?_,?_,h₁.trans_eq ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  · rw [real_inner_smul_right,he,mul_zero]
  · have hh : ⟪z.val,p⟫ = ‖p‖^2 := by
      conv_lhs => arg 2; rw [show z.val = p + ⟪z.val,c.val⟫ • c.val by
        unfold p; rw [sub_add_cancel]]
      rw [inner_add_left,real_inner_smul_left,he,mul_zero,add_zero,real_inner_self_eq_norm_sq]
    rw [real_inner_smul_right,inner_sub_left,he,sub_zero,hh,sq,inv_mul_cancel_left₀ hn.ne']

end Curvature.Initial.FarSkew
