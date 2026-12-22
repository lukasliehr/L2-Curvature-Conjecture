import Curvature.Initial.ForcedStrip.SecondNormal.Bulk

/-!
# Second angular derivative of the normal

Lemma 49.26 (`st:initial-angular:Z-bounds`). The normal component
and both graph remainders are measured on the same datum, with
the incoming vector −ω. The resulting constant depends only on
the prescribed strip bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (mixedComponents multiplier stripSup)
open Low (vectorSize)
open Phase (coordinate)
open Bulk (rowsCost rowsCost_finite)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

def recovery (CL : ℝ) :=
  ENNReal.ofReal (VectorTrace.constant CL) * dataCost CL + ENNReal.ofReal (halfCost CL)

def combinedCost (CL : ℝ) :=
  ENNReal.ofReal (multiplierCost CL) + rowsCost CL + recovery CL

theorem cost_finite (CL : ℝ) : combinedCost CL < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,rowsCost_finite CL⟩,
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (dataCost_finite CL),ENNReal.ofReal_lt_top⟩⟩

def constant (CL : ℝ) := 1 + (combinedCost CL).toReal

theorem constant_one (CL : ℝ) : 1 ≤ constant CL :=
  le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem cost_le (CL : ℝ) : combinedCost CL ≤ ENNReal.ofReal (constant CL) := by
  rw [constant,ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (cost_finite CL).ne]
  exact le_add_self

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)

local notation "Z" => F.Z w g d
local notation "T" => F.T₂ w g d
local notation "δ" => ENNReal.ofReal ε
local notation "Y" => F.Z₂ w g d
local notation "A" => F.A₂ w g d
local notation "X" => (A + δ * (1+Y))
local notation "C" => ENNReal.ofReal (constant CL)

def error (F : Phase) (w : Sphere) (g : Field) (d : Direction w) :=
  stripSup F w (fun x => ‖F.Z w g d x + w.val‖)

theorem sizes (F : Phase) (w : Sphere) (g : Field) (d : Direction w) :
    F.secondThetaSize w g d + F.Z₂ w g d + error F w g d =
      VectorTrace.resultSize F g w (F.Z w g d) (F.T₂ w g d) (-w.val) +
        mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w (F.Z w g d))) := by
  have he : F.Z w g d - (fun _ => -w.val) = F.secondRemainder w g d := by
    funext x
    rw [Pi.sub_apply,sub_neg_eq_add]
    rfl
  rw [Phase.secondThetaSize,Phase.Z₂,Phase.secondNormalSize,VectorTrace.resultSize,he,error]
  simp only [sub_neg_eq_add]
  ring

include H hε

theorem estimate :
    multiplier F g w (vectorSize g Z) (F.vectorPLength g w Z) ≤ C * (1 + Y) ∧
    F.tensorNorm g w 2 T ≤ C * (Y + δ) ∧
    F.secondThetaSize w g d + Y + error F w g d ≤ C * X := by
  have hs := First.small H.ambient.constant hε
  have hm : ENNReal.ofReal (multiplierCost CL) + rowsCost CL ≤ C :=
    le_self_add.trans (cost_le CL)
  refine ⟨(multiplier_bound H hs d).trans (mul_le_mul_left (le_self_add.trans hm) _),
    (Bulk.tensor_bound H hε d).trans (mul_le_mul_left hm _),?_⟩
  rw [sizes]
  refine (add_le_add (graph_bound H hε d) (normal_half H hε d)).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_left ((show recovery CL ≤ combinedCost CL from le_add_self).trans (cost_le CL)) _

end Curvature.Initial.ForcedStrip.SecondNormal
