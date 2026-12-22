import Curvature.Initial.ForcedStrip.SecondNormal.Derivatives.Rows
import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Endomorphism

/-!
# The two rank-one corrections in the equation for Z

For `st:initial-angular:Z-bounds`, combine the two derivative pairs
with the same constant from the estimates on the acceleration and its
variation. The resulting quantity is measured in the ambient metric.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times length)
open Norms (timeMeasure timeSup leafLp stripSup stripLp mixedH mixedLp magnitude)
open Low (vectorSize kArray)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_continuous)
open VectorTrace (normalForm magnitude_continuous)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

namespace Derivatives

def endoCost (L C M c : ℝ≥0∞) := 2 * (2 * (2 * L) * M + c*M + 2 * (c*C + c*C))
def totalCost (L C M c : ℝ≥0∞) := traceCost L C M + rowCost L C M + endoCost L C M c

theorem finite {L C M c : ℝ≥0∞} (hL : L < ⊤) (hC : C < ⊤) (hM : M < ⊤) (hc : c < ⊤) :
    totalCost L C M c < ⊤ := by
  norm_num [totalCost,traceCost,rowCost,endoCost,ENNReal.add_lt_top,ENNReal.mul_lt_top_iff,
    hL,hC,hM,hc]

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)

local notation "α" => F.alpha g w
local notation "α₁" => F.δα w g d 1
local notation "T" => F.T₂ w g d
local notation "m" => normalForm F g w T
local notation "h" => VectorTrace.trace g T
local notation "β" => B F g w d
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal (First.constant CL)
local notation "L" => ENNReal.ofReal CL
local notation "M" => ENNReal.ofReal (multiplierCost CL)
local notation "Y" => (1 + F.Z₂ w g d)
local notation "R" => (δ * Y)
local notation "A" => F.A₂ w g d

variable {c : ℝ≥0∞}
include H hε

theorem endomorphism
    (ha : Estimate F g w 2 (F.vectorPLength g w α) (c*δ))
    (hb : Estimate F g w 4 (vectorSize g α₁) (c*δ))
    (hd : Estimate F g w 2 (F.vectorPLength g w α₁) (c*δ)) :
    stripLp F g w 2 (F.tensorPLength g w β) ≤ endoCost L C M c * R := by
  have hm := derivative_alpha H hε d
  have hn := times_Z H hε d ha
  have hh := over_Z F g d (pair_four H hb (dW_four H hε d))
  have hz := over_Z F g d (times_W H hε d hd)
  have ht : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have he := twice ((hm.add hn ht).add (twice (hh.add hz ht)) ht)
  refine (he.compare (v := F.tensorPLength g w β) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ hx => dB_le H d hx)).trans_eq ?_
  unfold endoCost
  ring

theorem total
    (ha : Estimate F g w 2 (F.vectorPLength g w α) (c*δ))
    (hb : Estimate F g w 4 (vectorSize g α₁) (c*δ))
    (hd : Estimate F g w 2 (F.vectorPLength g w α₁) (c*δ)) :
    stripLp F g w 2 (vectorSize g (F.dP g w h)) +
      stripLp F g w 2 (F.tensorPLength g w m) +
      stripLp F g w 2 (F.tensorPLength g w β) ≤ totalCost L C M c * (A + R) := by
  have hr : R ≤ A + R := le_add_self
  rw [totalCost,add_mul,add_mul]
  exact add_le_add (add_le_add (trace_bound H hε d)
    ((row H hε d).trans (mul_le_mul_right hr _)))
    ((endomorphism H hε d ha hb hd).trans (mul_le_mul_right hr _))

end Derivatives
end Curvature.Initial.ForcedStrip.SecondNormal
