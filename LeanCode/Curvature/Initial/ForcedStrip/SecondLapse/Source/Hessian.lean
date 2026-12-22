import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Hessian
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Closed
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Caps

/-!
# Hessian slots in the second angular variation

Lemma 49.25 (`st:initial-angular:second-A`). Project Z before
using the mixed Hessian formula. The double normal contribution
leaves exactly one multiple of Nq to be treated in the half order
dual space. The identities hold through both caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)
open Continuity (times frame length ricciLength)
open VectorTrace (covTwo sharp)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup)
open Low (vectorSize kArray)
open VectorTrace.Elliptic (form_le covTwo_le normal_length covTwo_theta)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_continuous full_tensor regular_k)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "T" => F.T₁ w g d
local notation "T₂" => F.T₂ w g d
local notation "θ" => F.thetaArray g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "v₁" => F.v w g d
local notation "v₂" => F.secondLapse w g d
local notation "Dₙ" => F.nScalar g w
local notation "Dₓ" => fderivWithin ℝ

def projectedZ (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  F.projection g w x (F.Z w g d x)

include H

theorem projected_Z_eq (hx : x ∈ F.S w) :
    projectedZ F g w d x = Z x + form (g x) (W x) (W x) • N x := by
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hz := H.inverse.regular_Z H.ambient d
  have hw := H.inverse.regular_W H.ambient d
  have hg := (H.ambient.joint_form F).restrict w
  have he : form (g x) (N x) (Z x) = -form (g x) (W x) (W x) :=
    FirstNormal.closed_eq ((hg.apply hn).apply hz).smooth.continuousOn
      ((hg.apply hw).apply hw).smooth.continuousOn.neg
      (fun _ hm => (H.normalize_normal d hm).2) hx
  rw [projectedZ,Phase.projection,form_symm (H.ambient.data.metric_symm x) (Z x) (N x),
    he,neg_smul,sub_neg_eq_add]

theorem projected_Z_tangent (hx : x ∈ F.S w) : F.du w x (projectedZ F g w d x) = 0 :=
  F.projected_tangent w H.ambient.data.positive H.inverse hx _

theorem projected_Z_le (hx : x ∈ F.S w) :
    vectorSize g (projectedZ F g w d) x ≤ vectorSize g Z x :=
  LapseMultipliers.projection_le H hx _

theorem hessian_WW (hx : x ∈ F.S w) :
    F.hessian g w a x (W x) (W x) =
      F.hessianP g w a x (W x) (W x) + q x * F.theta g w x (W x) (W x) := by
  have hu := FirstNormal.W_tangent H d hx
  rw [H.hessian_tangent hx ((H.inverse.joint_a H.ambient).restrict w) hu hu,mul_comm]
  rfl

theorem hessian_NZ (hx : x ∈ F.S w) :
    F.hessian g w a x (N x) (Z x) =
      form (g x) (projectedZ F g w d x) (F.dP g w q x) -
        F.theta g w x (projectedZ F g w d x) (p x) -
        form (g x) (W x) (W x) *
          (Dₙ q x + (a x)⁻¹ * form (g x) (p x) (p x)) := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hp := H.ambient.data.positive
  have hz := projected_Z_tangent H d hx
  have he := H.hessian_mixed hx ha hz
  rw [form_symm (H.ambient.data.metric_symm x) (projectedZ F g w d x),Phase.dP,
    F.projection_adjoint hp,F.projection_fixed w hp H.inverse hx _ hz,F.scalar_musical hp]
  change F.hessian g w a x (N x) (projectedZ F g w d x) =
    Dₓ q (F.S w) x (projectedZ F g w d x) -
      F.theta g w x (projectedZ F g w d x) (p x) at he
  rw [← he,projected_Z_eq H d hx,map_add,map_smul,smul_eq_mul,H.hessian_normal hx ha]
  simp only [Phase.q,add_sub_cancel_right]

theorem hessian_WW_le (hx : x ∈ F.S w) :
    |F.hessian g w a x (W x) (W x)| ≤
      (F.hessianLength g w a x + |q x| * magnitude g θ x) * vectorSize g W x ^ 2 := by
  rw [hessian_WW H d hx]
  have h₁ := FirstTheta.hessianP_le H ((H.inverse.joint_a H.ambient).restrict w) hx (W x) (W x)
  have h₂ := covTwo_le (H.ambient.data.positive x) (θ x) (W x) (W x)
  rw [covTwo_theta,Phase.thetaForm_apply] at h₂
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))).trans_eq
    (by unfold magnitude vectorSize; ring)

theorem hessian_NZ_le (hx : x ∈ F.S w) (ha : 1/2 ≤ a x) :
    |F.hessian g w a x (N x) (Z x) + form (g x) (W x) (W x) * Dₙ q x| ≤
      vectorSize g Z x * (vectorSize g (F.dP g w q) x + magnitude g θ x * vectorSize g p x) +
        2 * vectorSize g W x ^ 2 * vectorSize g p x ^ 2 := by
  have hp := H.ambient.data.positive x
  have hi := inv_pos.mpr (H.inverse.a_pos H.ambient.data.positive w hx)
  have hz := projected_Z_le H d hx
  have h₁ := form_le hp (projectedZ F g w d x) (F.dP g w q x)
  have h₂ := covTwo_le hp (θ x) (projectedZ F g w d x) (p x)
  rw [covTwo_theta,Phase.thetaForm_apply] at h₂
  rw [hessian_NZ H d hx,mul_add,← sub_sub,sub_right_comm,sub_add_cancel]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · refine (abs_sub ..).trans ((add_le_add h₁ h₂).trans ?_)
    refine le_trans (b := vectorSize g (projectedZ F g w d) x *
      (vectorSize g (F.dP g w q) x + magnitude g θ x * vectorSize g p x))
      (le_of_eq (by unfold vectorSize magnitude; ring)) ?_
    exact mul_le_mul_of_nonneg_right hz (add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _)))
  · rw [abs_mul,abs_mul,abs_of_pos hi]
    have hw := form_le hp (W x) (W x)
    have ht := form_le hp (p x) (p x)
    exact (mul_le_mul hw (mul_le_mul (FirstNormal.inv_bound ha) ht (abs_nonneg _) (by norm_num))
      (by positivity) (mul_self_nonneg _)).trans_eq (by unfold vectorSize; ring)

end Curvature.Initial.ForcedStrip.SecondLapse
