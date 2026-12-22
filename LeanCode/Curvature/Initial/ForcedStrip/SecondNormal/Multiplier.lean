import Curvature.Initial.ForcedStrip.SecondNormal.Multiplier.Tangent

/-!
# Multiplier bound for the second variation of the normal

Step 1 of `st:initial-angular:Z-bounds`. The bound on the field
includes the constant Cartesian remainder. The tangential derivative
loses only a term of order ε, from the ambient connection.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH horizontal)
open Phase (coordinate)
open Low (vectorSize symbolLength)
open VectorTrace (M cost)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

open Multiplier (tangentCost tangentCost_pos cost_pos)

def multiplierCost (CL : ℝ) := 6 * cost CL + 8 * tangentCost CL

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
local notation "Z" => F.Z w g d
local notation "Y" => F.Z₂ w g d
local notation "L" => ENNReal.ofReal CL
local notation "K" => ENNReal.ofReal (cost CL)
local notation "δ" => ENNReal.ofReal ε

theorem multiplierCost_one (hc : 1 ≤ CL) : 1 ≤ multiplierCost CL := by
  have ht := tangentCost_pos hc
  have hk := ENNReal.one_le_ofReal.mp (VectorTrace.cost_bounds hc).1
  unfold multiplierCost
  linarith

theorem multiplierCost_eq (hc : 1 ≤ CL) :
    ENNReal.ofReal (multiplierCost CL) = 6 * K + 8 * ENNReal.ofReal (tangentCost CL) := by
  have hk := cost_pos hc
  have ht := tangentCost_pos hc
  rw [multiplierCost,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
  simp only [ENNReal.ofReal_ofNat]

theorem tangentCost_le (hc : 1 ≤ CL) :
    ENNReal.ofReal (tangentCost CL) ≤ ENNReal.ofReal (multiplierCost CL) := by
  rw [multiplierCost_eq hc]
  exact (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 8)).trans le_add_self

include H hsmall

theorem multiplier_bound :
    Norms.multiplier F g w (vectorSize g Z) (F.vectorPLength g w Z) ≤
      ENNReal.ofReal (multiplierCost CL) * (1+Y) := by
  have he : Y + δ ≤ 1 + Y := by
    rw [add_comm]
    exact add_le_add_left (ENNReal.ofReal_le_one.mpr H.ambient.unit) _
  rw [multiplierCost_eq H.ambient.constant,add_mul]
  refine add_le_add (Multiplier.value H d) (iSup₂_le fun s hs => ?_)
  exact (Multiplier.leaf H hsmall d hs).trans
    (mul_le_mul' (le_mul_of_one_le_left' (by norm_num)) he)

theorem value_bound : stripSup F w (vectorSize g Z) ≤ ENNReal.ofReal (multiplierCost CL) * (1+Y) :=
  le_self_add.trans (multiplier_bound H hsmall d)

theorem tangent_sup :
    timeSup (fun s => leafLp F g w s 2 (F.vectorPLength g w Z)) ≤
      ENNReal.ofReal (multiplierCost CL) * (Y+δ) :=
  iSup₂_le fun _ hs => (Multiplier.leaf H hsmall d hs).trans
    (mul_le_mul_left (tangentCost_le H.ambient.constant) _)

theorem tangent_bulk :
    stripLp F g w 2 (F.vectorPLength g w Z) ≤ ENNReal.ofReal (multiplierCost CL) * (Y+δ) := by
  rw [multiplierCost_eq H.ambient.constant,add_mul,mul_assoc (8:ℝ≥0∞)]
  exact (Multiplier.bulk H hsmall d).trans le_add_self

omit hsmall in
theorem tangent_mixed (_hsmall : CL*ε ≤ 1/2) (e : Direction w) :
    mixedLp F g w 2 4 (F.vectorPLength g w (F.Z w g e)) ≤
      ENNReal.ofReal (multiplierCost CL) * (F.Z₂ w g e + δ) :=
  (Multiplier.mixed H e).bound.trans
    (mul_le_mul_left (tangentCost_le H.ambient.constant) _)

end Curvature.Initial.ForcedStrip.SecondNormal
