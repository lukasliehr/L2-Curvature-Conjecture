import Curvature.Initial.ForcedStrip.SecondNormal.Bulk.NormalRow
import Curvature.Initial.ForcedStrip.SecondNormal.Acceleration
import Curvature.Initial.ForcedStrip.SecondNormal.Geometry

/-!
# The two acceleration products and the undifferentiated tensor

Lemma 49.26 (`st:initial-angular:Z-bounds`). Bound the normal row
and the endomorphism at the same two orders before estimating T.
The sum of these estimates is small relative to 1 + Z₂.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Bulk
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (magnitude stripLp)
open VectorTrace (magnitude_continuous normalForm)
open FirstNormal.Bulk (Estimate W_continuous)
open Low (vectorSize)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 490000

def endoCost (CL : ℝ) :=
  ENNReal.ofReal (accelerationCost CL (First.constant CL)) *
    (ENNReal.ofReal (multiplierCost CL) + 2 * ENNReal.ofReal (First.constant CL))

theorem endoCost_finite (CL : ℝ) : endoCost CL < ⊤ := by
  unfold endoCost
  finiteness

def rowsCost (CL : ℝ) := normalCost CL + endoCost CL

theorem rowsCost_finite (CL : ℝ) : rowsCost CL < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨normalCost_finite CL,endoCost_finite CL⟩

variable {F : Phase} {g k : Field} {w : Sphere} {τ : Types} {CL ε : ℝ}
    (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)

local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "T" => F.T₂ w g d
local notation "m" => normalForm F g w T
local notation "β" => B F g w d
local notation "δ" => ENNReal.ofReal ε
local notation "Y" => F.Z₂ w g d
local notation "A" => ENNReal.ofReal (accelerationCost CL (First.constant CL))

include H hε

theorem endomorphism :
    Row F g w (magnitude g β) (endoCost CL * δ * (1+Y)) := by
  have hs := First.small H.ambient.constant hε
  have ho := First.estimate H hε d
  have ha : Row F g w (vectorSize g (F.alpha g w)) (A * δ) :=
    ⟨alpha_two H hs ho,alpha_mixed H hs ho⟩
  have hd : Row F g w (vectorSize g (F.δα w g d 1)) (A * δ) :=
    ⟨delta_two H hs ho,delta_mixed H hs ho⟩
  have hz := Row.right H ha (Z_continuous H d) (value_bound H hs d)
  have hw := Row.right H hd (W_continuous H d) (W_sup H hε d)
  have hc := magnitude_continuous H (regular_B H d)
  refine (Row.mono H (Row.add H hz (Row.twice H hw)) hc
    (fun _ => Norms.length_nonneg _ _) (fun x _ => B_le H d x)).enlarge ?_
  exact le_of_eq (by unfold endoCost; ring)

theorem mixed :
    Norms.mixedLp F g w 2 4 (magnitude g m) + Norms.mixedLp F g w 2 4 (magnitude g β) ≤
      rowsCost CL * δ * (1+Y) := by
  rw [rowsCost,add_mul,add_mul]
  exact add_le_add (normal_row H hε d).mixed.bound (endomorphism H hε d).mixed.bound

theorem tensor_bound : F.tensorNorm g w 2 T ≤
    (ENNReal.ofReal (multiplierCost CL) + rowsCost CL) * (Y + δ) := by
  have hs := First.small H.ambient.constant hε
  have ht : Estimate F g w 2 (F.vectorPLength g w Z)
      (ENNReal.ofReal (multiplierCost CL) * (Y + δ)) :=
    ⟨LapseMultipliers.tangent_continuous H (H.inverse.regular_Z H.ambient d),
      tangent_bulk H hs d⟩
  have hn := (normal_row H hε d).strip
  have hb := (endomorphism H hε d).strip
  have hh := (ht.add hb (by norm_num)).add hn (by norm_num)
  refine (hh.compare (fun _ _ => Norms.length_nonneg _ _) (fun _ hx => T_le H d hx)).trans ?_
  have he : δ * (1 + Y) ≤ Y + δ := by
    rw [mul_add,mul_one,add_comm]
    exact add_le_add (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit)) le_rfl
  rw [add_mul _ (rowsCost CL)]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right he (rowsCost CL)))
  exact le_of_eq (by unfold rowsCost; ring)

end Curvature.Initial.ForcedStrip.SecondNormal.Bulk
