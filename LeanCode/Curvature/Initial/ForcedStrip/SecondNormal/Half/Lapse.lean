import Curvature.Initial.ForcedStrip.SecondNormal.Half.Inputs

/-!
# The second lapse variation as a leaf coefficient

Lemma 49.26 (`st:initial-angular:Z-bounds`). Control the coefficient
on a good time slice by the order three-halves norm. The trace of p
is uniform, so integration uses only the mixed norm of the second
lapse variation.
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

def lapseCost (CL : ℝ) :=
  ENNReal.ofReal CL * (2 * ENNReal.ofReal (VectorTrace.cost CL)) * (29 * ENNReal.ofReal CL ^ 2)

theorem lapseCost_finite (CL : ℝ) : lapseCost CL < ⊤ := by unfold lapseCost; finiteness

include H hε

theorem leaf_coefficient {f : Ambient → ℝ} (hf : Regular (F.S w) f) (hs : s ∈ times 2)
    (ht : leafH F w s (3/2) f < ⊤) :
    Leaf.coefficient g F w s (coefficientField f) ≤
      2 * ENNReal.ofReal (VectorTrace.cost CL) * leafH F w s (3/2) f := by
  obtain ⟨_,he,hc⟩ := VectorTrace.cost_bounds H.ambient.constant
  have hh := FirstNormal.slice_mono F w f s (by norm_num : (5:ℝ)/4 ≤ 3/2)
  rw [LapseMultipliers.scalar_coefficient H w hs hf,mul_assoc,two_mul]
  refine add_le_add ?_ ((FirstNormal.gradient_leaf H (First.small H.ambient.constant hε)
    hf hs).trans (mul_le_mul' hc (FirstNormal.slice_mono F w f s (by norm_num))))
  rw [leafLp,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun y => ?_)
  rw [Phase.pullScalar,← ofReal_norm,Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs,ofReal_norm]
  exact (VectorTrace.pointwise hf hs (hh.trans_lt ht) y).trans (mul_le_mul' he hh)

theorem lapse_product :
    Vec F w (v₂ • p) (lapseCost CL * δ * A) := by
  have hv := H.inverse.regular_secondLapse H.ambient d
  have hp := (H.inverse.joint_dP_a H.ambient).restrict w
  have hu := regular_smul hv hp
  have ht := A₂_high F g d
  have hA := (H.closure_finite d).2.2.2.1
  have hh := ht.trans_lt hA
  refine ⟨hu,ENNReal.mul_lt_top (ENNReal.mul_lt_top (lapseCost_finite CL)
    ENNReal.ofReal_lt_top) hA,?_⟩
  refine le_trans (Forcing.time_ae_le (measurable_sizeV hu.smooth.continuousOn) hh ?_)
    (mul_le_mul_right ht (lapseCost CL * δ))
  filter_upwards [show ∀ᵐ t ∂timeMeasure, t ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    Forcing.finite_time_ae hh] with t hs hf
  have hc := leaf_coefficient H hε hv hs hf
  have hz := FirstNormal.Half.p_trace H (First.small H.ambient.constant hε) hs w
  exact (FirstNormal.Half.scalar_smul H hs hv (hc.trans_lt (by finiteness))
    hp (hz.trans_lt (by finiteness))).trans
      ((mul_le_mul' (mul_le_mul_right hc _) hz).trans_eq (by unfold lapseCost; ring))

end Curvature.Initial.ForcedStrip.SecondNormal.Half
