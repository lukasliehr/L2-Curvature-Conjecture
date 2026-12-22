import Curvature.Initial.ForcedStrip.SecondNormal.Bulk.Rows
import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Contractions

/-!
# The normal row of the twice-varied second form

Lemma 49.26 (`st:initial-angular:Z-bounds`). Both factors of W in
the differentiated normal-slot condition have already been counted
in the pointwise inequality for m. The tensor derivative in this
row is the first variation.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Bulk
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (magnitude stripSup)
open Low (vectorSize)
open VectorTrace (magnitude_continuous normalForm regular_normalForm)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

def normalCost (CL : ℝ) :=
  let L := ENNReal.ofReal CL
  let C := ENNReal.ofReal (First.constant CL)
  2 * ((C + 2 * L * C) * C) + (9 * L + 2 * L) * ENNReal.ofReal (multiplierCost CL)

theorem normalCost_finite (CL : ℝ) : normalCost CL < ⊤ := by
  unfold normalCost
  finiteness

variable {F : Phase} {g k : Field} {w : Sphere} {τ : Types} {CL ε : ℝ}
    (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)

local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "T" => F.T₂ w g d
local notation "m" => normalForm F g w T
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal (First.constant CL)
local notation "L" => (1 + F.Z₂ w g d)

include H hε

theorem W_sup :
    stripSup F w (vectorSize g W) ≤ C * L :=
  (First.estimate H hε d).normal.trans (le_mul_of_one_le_right zero_le le_self_add)

theorem normal_row :
    Row F g w (magnitude g m) (normalCost CL * δ * L) := by
  have hs := First.small H.ambient.constant hε
  have hD := Row.right H (row_D H hε d) (FirstNormal.Bulk.W_continuous H d) (W_sup H hε d)
  have ht := Row.right H (row_theta H hs w) (Z_continuous H d) (value_bound H hs d)
  have hc := magnitude_continuous H (regular_normalForm H (H.inverse.regular_T₂ H.ambient d))
  refine (Row.mono H (Row.add H (Row.twice H hD) ht) hc
    (fun _ => Norms.length_nonneg _ _) (fun _ hx => m_le H d hx)).enlarge ?_
  exact le_of_eq (by unfold normalCost; dsimp only; ring)

end Curvature.Initial.ForcedStrip.SecondNormal.Bulk
