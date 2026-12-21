import Curvature.Initial.ForcedStrip.FirstNormal.Derivative.Norms

/-!
# First derivatives and multiplier size of the first angular normal

Lemma 49.22 (`st:initial-angular:W-bounds`), part 1. The derivative
bound keeps the factor ε multiplying the undifferentiated W. The
multiplier estimate keeps coefficient one on the separate supremum.
All constants are chosen before the strip datum or the direction.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (timeSup leafLp stripLp multiplier)
open Low (vectorSize)

def derivativeCost (CL : ℝ) := 18 * Derivative.singleCost CL

def multiplierCost (CL : ℝ) := 1 + derivativeCost CL

theorem derivativeCost_pos (CL : ℝ) (hc : 1 ≤ CL) : 0 < derivativeCost CL :=
  mul_pos (by norm_num) (Derivative.singleCost_pos hc)

theorem multiplierCost_one (CL : ℝ) (hc : 1 ≤ CL) : 1 ≤ multiplierCost CL :=
  le_add_of_nonneg_right (derivativeCost_pos CL hc).le

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "W" => F.W w g d
local notation "Y" => F.vectorDLength g w W
local notation "A" => F.A₁ w g d
local notation "T" => F.firstThetaSize w g d
local notation "M" => F.M₁ w g d
local notation "D" => ENNReal.ofReal (derivativeCost CL) * (T + A + ENNReal.ofReal ε*M)

include H hsmall

theorem derivative_bounds :
    timeSup (fun s => leafLp F g w s 2 Y) + stripLp F g w 2 Y + stripLp F g w 4 Y +
      stripLp F g w 2 (vectorSize g (F.vectorN g w W)) ≤ D := by
  have hh : timeSup (fun s => leafLp F g w s 2 Y) ≤
      ENNReal.ofReal (Derivative.singleCost CL) * (T + A + ENNReal.ofReal ε*M) :=
    iSup₂_le fun _ hs => Derivative.leaf_two H hsmall d hs
  refine (add_le_add (add_le_add (add_le_add hh (Derivative.strip_two H hsmall d))
    (Derivative.strip_four H hsmall d)) (Derivative.normal_two H hsmall d)).trans_eq ?_
  rw [derivativeCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 18),ENNReal.ofReal_ofNat]
  ring

theorem derivative_sup : timeSup (fun s => leafLp F g w s 2 Y) ≤ D :=
  le_self_add.trans <| le_self_add.trans <| le_self_add.trans <| derivative_bounds H hsmall d

theorem derivative_two : stripLp F g w 2 Y ≤ D :=
  le_add_self.trans <| le_self_add.trans <| le_self_add.trans <| derivative_bounds H hsmall d

theorem derivative_four : stripLp F g w 4 Y ≤ D :=
  le_add_self.trans <| le_self_add.trans <| derivative_bounds H hsmall d

theorem normal_two : stripLp F g w 2 (vectorSize g (F.vectorN g w W)) ≤ D :=
  le_add_self.trans (derivative_bounds H hsmall d)

theorem multiplier_bound :
    multiplier F g w (vectorSize g W) (F.vectorPLength g w W) ≤ M + D := by
  refine add_le_add le_rfl (iSup₂_le fun _ hs =>
    (Derivative.tangent_leaf_two H hsmall d hs).trans (mul_le_mul_left ?_ _))
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left
    (Derivative.singleCost_pos H.ambient.constant).le (by norm_num))

theorem derivative_four_coarse :
    stripLp F g w 4 Y ≤ ENNReal.ofReal (derivativeCost CL) * (M + A + T) := by
  refine (derivative_four H hsmall d).trans (mul_le_mul_right ?_ _)
  have he : ENNReal.ofReal ε * M ≤ M :=
    mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit)
  exact (add_le_add le_rfl he).trans_eq (by ac_rfl)

theorem multiplier_le :
    multiplier F g w (vectorSize g W) (F.vectorPLength g w W) ≤
      ENNReal.ofReal (multiplierCost CL) * (M + A + T) := by
  rw [multiplierCost,ENNReal.ofReal_add zero_le_one
    (derivativeCost_pos CL H.ambient.constant).le,ENNReal.ofReal_one,add_mul,one_mul]
  refine (multiplier_bound H hsmall d).trans (add_le_add
    (le_self_add.trans le_self_add) (mul_le_mul_right ?_ _))
  have he : ENNReal.ofReal ε * M ≤ M :=
    mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit)
  exact (add_le_add le_rfl he).trans_eq (by ac_rfl)

end Curvature.Initial.ForcedStrip.FirstNormal
