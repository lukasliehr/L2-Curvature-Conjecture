import Curvature.Initial.ForcedStrip.FirstNormal.Half.Scale

/-!
# Five terms in the normal variation

For `st:initial-angular:W-bounds`, first use the trace estimates on
θ and p. Leave the horizontal sizes of q and the projected gradient
of v inside the time integral. The coefficient K is the numerical
bound in the first derivative estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal.Half
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field Mat)
open Continuity (frame length times)
open Low (vectorSize)
open Norms (leafH leafLp stripLp componentsH components magnitude mixedH mixedComponents
  mixedLp timeLp timeMeasure timeSup multiplier stripSup)
open Sobolev (sum_coord_axis axis)
open LapseMultipliers (scalar scalarSlot vector vectorIndex p reciprocal)
open Phase (coordinate)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def traceCost (C R K : ℝ≥0∞) :=
  R*C*2*C*K*29*C^2 + R*C*(1+12*C)*29*C^2 + C*K*9*C^2

private theorem collect (C R K D Q B e : ℝ≥0∞) :
    R*(C*(K*B)*Q) + R*(C*2*(C*(K*B)*(29*C^2*e))) +
      R*(C*((1+12*C)*B)*(29*C^2*e)) + C*(K*B)*(9*C^2*e) + R*D =
    R*D + R*C*K*B*Q + traceCost C R K * (e*B) := by
  unfold traceCost
  ring

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {s : ℝ} {x : Ambient} {V Z : Ambient → Ambient} {f : Ambient → ℝ}
    (H : Datum T CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
    (hs : s ∈ times 2)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "p₀" => p F g w
local notation "q" => F.q g w
local notation "Θ" => F.thetaArray g w
local notation "B₀" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "C₀" => ENNReal.ofReal CL
local notation "δ" => ENNReal.ofReal ε
local notation "R₀" => ENNReal.ofReal (LapseMultipliers.constant CL)
local notation "U" => F.vectorN g w W
local notation "P" => F.dP g w v

include H hsmall hs

theorem leaf_estimate {K : ℝ≥0∞} (hK : K < ⊤) (hm : multV F g w W ≤ K * B₀)
    (hq : leafH F w s (1/2) q < ⊤) :
    sizeV F w s U ≤ R₀ * sizeV F w s P +
      R₀*C₀*K*B₀ * leafH F w s (1/2) q + traceCost C₀ R₀ K * (δ*B₀) := by
  let f := fun x => form (g x) (W x) (p₀ x)
  let A := fun x => F.shape g w x (W x)
  let L := reciprocal F g w 1
  let L₂ := reciprocal F g w 2
  have hw := H.inverse.regular_W H.ambient d
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hp : Regular (F.S w) p₀ := (H.inverse.joint_dP_a H.ambient).restrict w
  have hv := H.inverse.regular_v H.ambient d
  have hr := (H.inverse.joint_q H.ambient).restrict w
  have hf : Regular (F.S w) f := (((H.ambient.joint_form F).restrict w).apply hw).apply hp
  have hB := first_finite H d
  have hW : multV F g w W < ⊤ := hm.trans_lt (ENNReal.mul_lt_top hK hB)
  have ht := theta_trace (s := s) H hsmall hs w
  have hP := p_trace (s := s) H hsmall hs w
  have hN := normal_multiplier H w hsmall
  have hc := v_multiplier H hsmall d hs
  have ha : sizeV F w s A ≤ C₀*(K*B₀)*(9*C₀^2*δ) :=
    (vector_shape H hs hw hW (ht.trans_lt (by finiteness))).trans
      (mul_le_mul' (mul_le_mul_right hm _) ht)
  have hg : sizeV F w s (L • P) ≤ R₀ * sizeV F w s P :=
    power_smul H hsmall hs (by norm_num : (1:ℕ) ∈ Icc 1 3) (VectorTrace.regular_dP H hv)
  have hu : sizeV F w s (L • (q • W)) ≤ R₀ * (C₀*(K*B₀)*leafH F w s (1/2) q) :=
    (power_smul H hsmall hs (by norm_num : (1:ℕ) ∈ Icc 1 3) (regular_smul hr hw)).trans
      (mul_le_mul_right ((vector_smul H hs hw hW hr hq).trans
        (mul_le_mul_left (mul_le_mul_right hm _) _)) _)
  have hh : leafH F w s (1/2) f ≤ C₀*(K*B₀)*(29*C₀^2*δ) :=
    (vector_inner H hs hw hW hp (hP.trans_lt (by finiteness))).trans
      (mul_le_mul' (mul_le_mul_right hm _) hP)
  have hj : sizeV F w s (L • (f • N)) ≤ R₀ * (C₀*2*(C₀*(K*B₀)*(29*C₀^2*δ))) :=
    (power_smul H hsmall hs (by norm_num : (1:ℕ) ∈ Icc 1 3) (regular_smul hf hn)).trans
      (mul_le_mul_right ((vector_smul H hs hn (hN.trans_lt (by norm_num)) hf
        (hh.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top hK hB)) (by finiteness)))).trans
            (mul_le_mul' (mul_le_mul_right hN _) hh)) _)
  have hl : sizeV F w s (L₂ • (v • p₀)) ≤ R₀ * (C₀*((1+12*C₀)*B₀)*(29*C₀^2*δ)) :=
    (power_smul H hsmall hs (by norm_num : (2:ℕ) ∈ Icc 1 3) (regular_smul hv hp)).trans
      (mul_le_mul_right ((scalar_smul H hs hv (hc.trans_lt (ENNReal.mul_lt_top (by finiteness) hB)) hp
        (hP.trans_lt (by finiteness))).trans (mul_le_mul' (mul_le_mul_right hc _) hP)) _)
  have he : EqOn U (L • (q • W) + L • (f • N) + L₂ • (v • p₀) - A - L • P) (F.S w) := by
    intro x hx
    have hsm (r : Ambient → ℝ) (Z : Ambient → Ambient) : (r • Z) x = r x • Z x := rfl
    simp only [normal_eq H d hx,Pi.sub_apply,Pi.add_apply,hsm,L,L₂,reciprocal,pow_one,A,f,p]
    simp only [smul_smul]
    abel
  rw [sizeV_congr hs he,← collect]
  have hs₁ := (sizeV_add F w s _ _).trans (add_le_add hu hj)
  have hs₂ := (sizeV_add F w s _ _).trans (add_le_add hs₁ hl)
  have hs₃ := (sizeV_sub F w s _ _).trans (add_le_add hs₂ ha)
  exact (sizeV_sub F w s _ _).trans (add_le_add hs₃ hg)

end Curvature.Initial.ForcedStrip.FirstNormal.Half
