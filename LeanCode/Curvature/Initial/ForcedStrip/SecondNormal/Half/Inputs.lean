import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Basic
import Curvature.Initial.ForcedStrip.SecondNormal.Half.Basic
import Curvature.Initial.ForcedStrip.SecondNormal.Bulk.Gradient
import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Acceleration

/-!
# First-order inputs at horizontal order one half

Lemma 49.26 (`st:initial-angular:Z-bounds`). Bound the two normal
multipliers and the gradients, q and r on the same datum. A trace
bound is uniform in time and therefore costs two upon integration.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Half

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open VectorTrace (covTwo sharp regular_prod)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup timeLp timeMeasure
  mixedComponents componentsH components leafH)
open Low (vectorSize)
open Phase (coordinate)
open LapseMultipliers (reciprocal coefficientField)
open FirstNormal.Half (sizeV multV regular_smul measurable_sizeV)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)
    {s : ℝ} {x : Ambient}

theorem Vec.adjust {V : Ambient → Ambient} {c t : ℝ≥0∞}
    (hv : Vec F w V c) (h : c = t) : Vec F w V t := h ▸ hv

theorem Vec.increase {V : Ambient → Ambient} {c u t : ℝ≥0∞}
    (hv : Vec F w V (c * u)) (hc : c < ⊤) (ht : t < ⊤) (h : u ≤ t) :
    Vec F w V (c * t) :=
  hv.enlarge (ENNReal.mul_lt_top hc ht) (mul_le_mul_right h _)

include H in
theorem Coefficient.sharp_bound {V : Ambient → Ambient} {c t : ℝ≥0∞}
    (hv : Coefficient F g w V c) {u : Ambient → AmbientTensor 0 2}
    (hu : Regular (F.S w) u) (ht : t < ⊤) (he : ∀ s ∈ times 2, componentsH F w s (1/2)
      (components u) ≤ t) :
    Vec F w (fun x => sharp (g x) (u x) (V x)) (ENNReal.ofReal CL * c * t * 2) := by
  have hr := ((H.ambient.joint_inverse F).restrict w).apply
    ((hu.post VectorTrace.covTwoL.contDiff).apply hv.regular)
  refine Vec.uniform hr (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.finite) ht) fun s hs => ?_
  rw [← FirstNormal.Half.vector_row]
  refine (FirstNormal.Half.vector_multiplier H hs τ.covariant τ.vector
    FirstNormal.Half.shapePlan hv.regular (hv.bound.trans_lt hv.finite) hu
    ((he s hs).trans_lt ht) _ (fun x _ => Forcing.Weak.raise_plan
      (H.ambient.data.positive x) _ _)).trans ?_
  exact mul_le_mul' (mul_le_mul_right hv.bound _) (he s hs)

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "v₁" => F.v w g d
local notation "v₂" => F.secondLapse w g d
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "K" => ENNReal.ofReal (First.constant CL)
local notation "R" => ENNReal.ofReal (LapseMultipliers.constant CL)
local notation "δ" => ENNReal.ofReal ε
local notation "A" => F.A₂ w g d
local notation "L" => (1 + F.Z₂ w g d)
local notation "b" => (F.A₂ w g d + ENNReal.ofReal ε * (1 + F.Z₂ w g d))

include H

theorem budget_finite : b < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨(H.closure_finite d).2.2.2.1,ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.one_lt_top,(H.closure_finite d).2.2.2.2.2⟩)⟩

omit H in
theorem small_le (F : Phase) (g : Field) (d : Direction w) (ε : ℝ) :
    ENNReal.ofReal ε ≤ F.A₂ w g d + ENNReal.ofReal ε * (1 + F.Z₂ w g d) :=
  (le_mul_of_one_le_right zero_le le_self_add).trans le_add_self

theorem second_gradient : Vec F w (F.dP g w v₂) (C * A) :=
  ⟨VectorTrace.regular_dP H (H.inverse.regular_secondLapse H.ambient d),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.closure_finite d).2.2.2.1,dw_half H d⟩

include hε

theorem W_coeff : Coefficient F g w W (2*K) :=
  ⟨H.inverse.regular_W H.ambient d,by finiteness,
    SecondLapse.Factors.W_multiplier H (First.estimate H hε d)⟩

theorem N_coeff (w : Sphere) : Coefficient F g w (F.N g w) 2 :=
  ⟨(H.inverse.joint_N H.ambient).restrict w,by norm_num,
    FirstNormal.Half.normal_multiplier H w (First.small H.ambient.constant hε)⟩

theorem r_bound : Scalar F w r (K * δ) :=
  ⟨H.inverse.regular_r H.ambient d,by finiteness,(First.estimate H hε d).r_half⟩

theorem q_bound (w : Sphere) : Scalar F w (F.q g w) (4*C^2 * δ) :=
  ⟨(H.inverse.joint_q H.ambient).restrict w,by finiteness,
    FirstNormal.Half.q_half H w (First.small H.ambient.constant hε)⟩

theorem p_bound (w : Sphere) :
    Vec F w (F.dP g w (F.a g w)) ((29*C^2*2)*δ) := by
  refine (Vec.uniform ((H.inverse.joint_dP_a H.ambient).restrict w)
    (show 29*C^2*δ < ⊤ by finiteness) (fun _ hs =>
      FirstNormal.Half.p_trace H (First.small H.ambient.constant hε) hs w)).adjust ?_
  ring

theorem v_gradient : Vec F w (F.dP g w v₁) ((C*K)*δ) := by
  have hv := H.inverse.regular_v H.ambient d
  rw [mul_assoc]
  exact ⟨VectorTrace.regular_dP H hv,by finiteness,
    (FirstNormal.gradient_mixed_half H hv).trans
      (mul_le_mul_right (First.estimate H hε d).v_two _)⟩

theorem T_W : Vec F w (fun x => sharp (g x) (T x) (W x)) ((C*(2*K)*K*2)*δ) := by
  refine ((W_coeff H hε d).sharp_bound H (H.inverse.regular_T₁ H.ambient d)
    (show K*δ < ⊤ by finiteness) (fun s hs =>
      (le_iSup₂_of_le s hs le_rfl).trans (First.estimate H hε d).trace_theta)).adjust ?_
  ring

theorem v_coefficient (hs : s ∈ times 2) :
    Leaf.coefficient g F w s (coefficientField v₁) ≤ (1+12*C)*(2*K) := by
  have he := First.estimate H hε d
  have hl := he.1.trans (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit))
  refine (FirstNormal.Half.v_multiplier H (First.small H.ambient.constant hε) d hs).trans
    (mul_le_mul_right ?_ _)
  rw [two_mul,add_assoc]
  exact add_le_add he.normal hl

end Curvature.Initial.ForcedStrip.SecondNormal.Half
