import Curvature.Parabolic.Graph.Restart

/-!
# Selection by the fixed point on the unshifted unit ball

The trace is the original order-six datum. The same choice of
remainder appears in the pointwise and Sobolev conclusions.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Graph.Reduction.Family
open Sobolev (Domain Hs)
open Energy (Times)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 6144
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 620000
attribute [local instance 2500] correctionNorm

variable {d : ℕ} (F : Family d)

theorem selection {l : Domain d} (hl : l ∈ F.Λ) :
    let S := Solve.S F.T_pos F.T_le 4 2
    let V := (F.data_at (F.at_zero hl)).forcing (F.trace (l,0)) (hT := F.T_pos)
    let w := F.correction (l,0)
    F.trace (l,0) = orderSix (F.v 6 l) ∧ ‖w‖ ≤ 1 ∧ S (V w) = w ∧
    (∀ v, ‖v‖ ≤ 1 → S (V v) = v → v = w) ∧
    (∀ t : Times F.T, ∀ y, F.result.value (l,t.val,y) = rep
      (Coefficients.trace5 (F.trace (l,0)) + Coefficients.path5 (hT := F.T_pos) w t) y) := by
  have hp := F.at_zero hl
  exact ⟨F.trace_zero l,(F.solved.bound _ hp).trans (by norm_num),
    F.correction_eq hp,F.correction_unique hp,
    fun t y => (F.value hl t y).trans
      (congrArg (fun u : H 5 => rep u y) (F.lifted_apply l t))⟩

end Curvature.Parabolic.Graph.Reduction.Family
