import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Embedding
import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Lapse
import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Vector
import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Basic

/-!
# Weak terms in the second lapse variation

For `st:initial-angular:second-A`, contraction with W preserves
negative half order. To multiply Nq by the squared length of W,
first apply W as a vector coefficient and then apply the same W
by metric contraction. Both operations use the given (P3)(iv).
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH)
open FirstNormal.Bulk (Estimate)
open Forcing (MixedEstimate scalar_measurable mixed_combine)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Weak
open RicciCoordinates (form form_symm)
open FirstNormal.Half (regular_smul)

variable {τ : Types} {CL ε C₁ : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {d : Direction w} (H : Datum τ CL ε g k F) (hfirst : First.Output F g w d ε C₁)

local notation "W" => F.W w g d
local notation "Q" => F.nScalar g w (F.q g w)
local notation "r" => F.r w g d
local notation "L" => ENNReal.ofReal CL
local notation "δ" => ENNReal.ofReal ε

def wrCost (CL C₁ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal CL * (2 * ENNReal.ofReal C₁) * (ENNReal.ofReal CL * ENNReal.ofReal C₁)

def wwCost (CL C₁ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal CL * (2 * ENNReal.ofReal C₁) *
    (ENNReal.ofReal CL * (2 * ENNReal.ofReal C₁) * ENNReal.ofReal CL)

theorem wrCost_lt_top (CL C₁ : ℝ) : wrCost CL C₁ < ⊤ := by unfold wrCost; finiteness
theorem wwCost_lt_top (CL C₁ : ℝ) : wwCost CL C₁ < ⊤ := by unfold wwCost; finiteness

include H

theorem Wr_eq {x : Ambient} (hx : x ∈ F.S w) :
    form (g x) (W x) (F.dP g w r x) = fderivWithin ℝ r (F.S w) x (W x) := by
  rw [form_symm (H.ambient.data.metric_symm x),Phase.dP,F.projection_adjoint H.ambient.data.positive,
    F.projection_fixed w H.ambient.data.positive H.inverse hx _ (FirstNormal.W_tangent H d hx),
    F.scalar_musical H.ambient.data.positive]

include hfirst

theorem Wr :
    Half F w (fun x => fderivWithin ℝ r (F.S w) x (W x)) (wrCost CL C₁ * δ) := by
  have hw := H.inverse.regular_W H.ambient d
  have hr := VectorTrace.regular_dP H (H.inverse.regular_r H.ambient d)
  have he := inner H hw (Factors.W_multiplier H hfirst) hr (Factors.dr_negative H hfirst)
    (by finiteness) (by finiteness)
  exact (he.congr (fun _ hx => Wr_eq H hx)).enlarge (by unfold wrCost; exact le_of_eq (by ring))

theorem WWQ :
    Half F w (fun x => form (g x) (W x) (W x) * Q x) (wwCost CL C₁ * δ) := by
  have hw := H.inverse.regular_W H.ambient d
  have hq := H.inverse.regular_nScalar H.ambient ((H.inverse.joint_q H.ambient).restrict w)
  have hm := Factors.W_multiplier H hfirst
  have hb : mixedH F w 2 (-1/2) Q ≤ L * δ := by
    rw [← ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
    exact le_add_self.trans (H.low.lapse w)
  have ht := smul H hw hm hq hb (by finiteness) (by finiteness)
  have he := inner H hw hm (regular_smul hq hw) ht (by finiteness) (by finiteness)
  refine (he.enlarge (show _ ≤ wwCost CL C₁ * δ from le_of_eq (by unfold wwCost; ring))).congr ?_
  intro x _
  change form (g x) (W x) (Q x • W x) = form (g x) (W x) (W x) * Q x
  rw [map_smul,smul_eq_mul,mul_comm]

end Weak
end Curvature.Initial.ForcedStrip.SecondLapse
