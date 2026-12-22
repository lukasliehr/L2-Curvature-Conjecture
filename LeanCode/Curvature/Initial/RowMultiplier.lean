import Curvature.Initial.RowMultiplier.Orientation
import Curvature.Initial.RowMultiplier.Insert

/-!
# One angular multiplier for the bulk part of a separated row

Lemma 62.19 (`st:fd084-1:integrate-row`). Fix the opposite angle and
apply the transverse estimate to all restrictions of the divided
input. The rectangular estimate inserts the same direction polynomial
on either side, retaining the square-root gain and the radial scale.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowMultiplier
open Angular (Sphere Space)
open StructuredSymbol (Pair)
open CapIncrements (evaluate)
open RowDecomposition (qBound qBound_one)
open RowRadial (b)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

variable {P : Pair} {Q : Rows.Value} {K Cco cT : ℝ} (h : CapTests.Tests P K Cco cT)
    (hq : Rows.Polynomial Q) (f : P.pair.left.inputs) (g : P.pair.right.inputs)

local notation "L" => P.pair.left
local notation "R" => P.pair.right
local notation "C" => CapFactor.cost P.C₁ P.caps.c P.caps.C₀ K Cco cT
local notation "U" => qBound hq P.caps.c P.C₁ P.c₀ P.c₁ P.c₂
local notation "B" => cost C P.caps.C₀ P.caps.c U

include h hq

theorem left_bound {j : ℕ} (hj : j ≤ 1) {z : Sphere} (hz : z ∈ (R).cap) :
    eLpNorm (left P Q f g j z) 2 volume ≤ ENNReal.ofReal
      (B * √(P.caps.Λ * P.caps.scale / P.d) * P.D^j * P.caps.Λ⁻¹ * b R g z) * ‖f.val‖ₑ := by
  obtain ⟨hb,ht⟩ := power_bound (CapFactor.left_one h) (CapFactor.left h) hj
  rw [show left P Q f g j z = _ from funext (left_eq P f g Q j z)]
  exact insert P L R f g false hb (CapFactor.cost_nonneg ..)
    (pow_nonneg (zero_le_one.trans P.size) _) ht hz (qBound_one hq ..)
    (fun x w => evaluate Q P x one_pos one_pos w z)
      (left_section P hq z) (left_disk P hq h.hessian hz)

theorem right_bound {j : ℕ} (hj : j ≤ 1) {w : Sphere} (hw : w ∈ (L).cap) :
    eLpNorm (right P Q f g j w) 2 volume ≤ ENNReal.ofReal
      (B * √(P.caps.Λ * P.caps.scale / P.d) * P.D^j * P.caps.Λ⁻¹ * b L f w) * ‖g.val‖ₑ := by
  obtain ⟨hb,ht⟩ := power_bound (CapFactor.right_one h) (CapFactor.right h) hj
  rw [show right P Q f g j w = _ from funext (right_eq P f g Q j w)]
  exact insert P R L g f true hb (CapFactor.cost_nonneg ..)
    (pow_nonneg (zero_le_one.trans P.size) _) ht hw (qBound_one hq ..)
    (fun x z => evaluate Q P x one_pos one_pos w z)
      (right_section P hq w) (right_disk P hq h.hessian hw)

theorem estimate : Estimate P Q f g B :=
  ⟨fun {_j} hj {_z} hz => left_bound h hq f g hj hz,
    fun {_j} hj {_w} hw => right_bound h hq f g hj hw⟩

end Curvature.Initial.RowMultiplier
