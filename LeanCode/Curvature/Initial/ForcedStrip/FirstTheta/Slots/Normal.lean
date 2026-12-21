import Curvature.Initial.ForcedStrip.FirstTheta.Slots.Basic
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Contractions

/-!
# The remaining normal slots of the differentiated angular variation

Lemma 49.23 (`st:initial-angular:first-T`). Differentiate
T(N,·) = -θ(W,·) as an identity of ambient one-forms. No tangency is
needed for the remaining slot. In particular its normal component
is included in the bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "L" => F.leafFrame g w
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


include H

theorem normal_argument {A : Ambient → AmbientTensor 0 2} (hA : Regular (F.S w) A)
    (hx : x ∈ F.S w) (Z : Ambient) :
    covTwo (F.tensorN g w A x) (N x) Z =
      covOne (F.tensorN g w (normalForm F g w A) x) Z -
        covTwo (A x) (F.vectorN g w N x) Z := by
  rw [Phase.tensorN,Phase.tensorN,covTwo_tensorD,covOne_tensorD,
    normalForm_deriv H hA hx,normalForm_apply,Phase.vectorN,Phase.vectorD,map_add,add_apply]
  ring

theorem normal_symm (hx : x ∈ F.S w) (Y Z : Ambient) :
    covTwo (F.tensorN g w T x) Y Z = covTwo (F.tensorN g w T x) Z Y := by
  have he := J_symm H (H.inverse.regular_T₁ H.ambient d)
    (FirstNormal.symmetric H d) hx (N x) Y Z
  rwa [J_pair H,J_pair H] at he

theorem normal_slot (hx : x ∈ F.S w) (Z : Ambient) :
    covTwo (F.tensorN g w T x) (N x) Z =
      -covTwo (F.tensorN g w θ x) (W x) Z -
        covTwo (θ x) (F.vectorN g w W x) Z -
        covTwo (T x) (F.vectorN g w N x) Z := by
  rw [normal_argument H (H.inverse.regular_T₁ H.ambient d) hx]
  exact congrArg (· - covTwo (T x) (F.vectorN g w N x) Z)
    (FirstNormal.m_derivative H d hx (N x) Z)

/-- The double normal entry has both corrections from the moving normal. -/
theorem double_normal (hx : x ∈ F.S w) :
    covTwo (F.tensorN g w T x) (N x) (N x) =
      2 * F.theta g w x (W x) (F.vectorN g w N x) := by
  have ht := (H.inverse.joint_thetaArray H.ambient).restrict w
  have hp := H.ambient.data.positive
  have hz : EqOn (normalForm F g w θ) 0 (F.S w) := by
    intro z h
    apply PiLp.ext
    intro I
    change covTwo (θ z) (N z) (Sobolev.axis (I.2 0)) = 0
    rw [covTwo_theta,Phase.thetaForm_apply]
    exact (F.theta_normal hp w H.inverse h _).1
  have hh : F.tensorN g w (normalForm F g w θ) x = 0 := by
    have hd := fderivWithin_congr (𝕜 := ℝ) hz (hz hx)
    ext I
    simp [Phase.tensorN,Phase.tensorD,hd,hz hx,array,entries,Tensor.covar_apply]
  have hs := J_symm H ht (fun z hz Y Z => by
    rw [covTwo_theta,Phase.thetaForm_apply,Phase.thetaForm_apply,H.theta_symm hz]) hx
    (N x) (W x) (N x)
  rw [J_pair H,J_pair H] at hs
  have hm := FirstNormal.m_eq H d hx (F.vectorN g w N x)
  rw [normalForm_apply] at hm
  rw [normal_slot H d hx,FirstNormal.symmetric H d x hx _ (N x),hm]
  change covTwo (F.tensorN g w θ x) (W x) (N x) =
    covTwo (F.tensorN g w θ x) (N x) (W x) at hs
  rw [hs,normal_argument H ht hx,hh,← covOneL_apply,map_zero,zero_apply,covTwo_theta]
  simp only [Phase.thetaForm_apply,(F.theta_normal hp w H.inverse hx _).2,
    H.theta_symm hx (F.vectorN g w N x) (W x)]
  ring

theorem tensorN_le {r t : ℕ} (hx : x ∈ F.S w) (A : Ambient → AmbientTensor r t) :
    Norms.length (g x) (F.tensorN g w A x) ≤ F.tensorDLength g w A x := by
  have h := FirstNormal.tensor_direction_le H w A x (N x)
  rwa [normal_length H hx,mul_one] at h

theorem vectorN_le (hx : x ∈ F.S w) (V : Ambient → Ambient) :
    length (g x) (F.vectorN g w V x) ≤ F.vectorDLength g w V x := by
  have h := FirstNormal.vector_direction_le H w V x (N x)
  rwa [normal_length H hx,mul_one] at h

/-- The full length of the normal row, including the double normal entry. -/
theorem normal_slot_le (hx : x ∈ F.S w) :
    length (g x) (sharp (g x) (F.tensorN g w T x) (N x)) ≤
      vectorSize g W x * F.tensorDLength g w θ x +
        magnitude g θ x * F.vectorDLength g w W x +
        magnitude g T x * F.vectorDLength g w N x := by
  let Z := sharp (g x) (F.tensorN g w T x) (N x)
  have hp := H.ambient.data.positive x
  have hn : 0 ≤ length (g x) Z := Real.sqrt_nonneg _
  rcases hn.eq_or_lt with h | h
  · rw [← h]
    exact add_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _)))
      (mul_nonneg (Norms.length_nonneg _ _) (Real.sqrt_nonneg _))
  apply le_of_mul_le_mul_right _ h
  change length (g x) Z * length (g x) Z ≤ _
  rw [← sq,length_sq hp,show form (g x) Z Z = _ from sharp_pair hp (F.tensorN g w T x) (N x) Z,normal_slot H d hx,
    add_mul,add_mul,mul_comm (vectorSize g W x)]
  refine (le_abs_self _).trans ((abs_sub ..).trans ?_)
  refine add_le_add ((abs_sub ..).trans ?_) ?_
  · rw [abs_neg]
    exact add_le_add
      ((covTwo_le hp _ _ Z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (tensorN_le H hx θ) (Real.sqrt_nonneg _)) hn))
      ((covTwo_le hp _ _ Z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (vectorN_le H hx W) (Norms.length_nonneg _ _)) hn))
  · exact (covTwo_le hp _ _ Z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (vectorN_le H hx N) (Norms.length_nonneg _ _)) hn)

end Curvature.Initial.ForcedStrip.FirstTheta
