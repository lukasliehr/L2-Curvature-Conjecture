import Curvature.Measure.BallVolume

/-!
# Open and closed Euclidean ball volumes for traces

Part 14, `st:xb-146:ball-volumes`. The real constants are
`unitBallVolume_two` and `unitBallVolume_three`. Both ball conventions
give the same answer also at radius zero.
-/

open MeasureTheory Metric
open scoped ENNReal Real

namespace Curvature
open Sobolev (Domain)

theorem ball_volumes {d : ℕ} (hd : d = 2 ∨ d = 3) (x : Domain d) {R : ℝ} (hR : 0 ≤ R) :
    volume (ball x R) < ∞ ∧ volume (closedBall x R) < ∞ ∧
    volume.real (ball x R) = unitBallVolume d * R ^ d ∧
    volume.real (closedBall x R) = unitBallVolume d * R ^ d := by
  have he := (ball_volume_two_three hd x R).1
  rw [max_eq_left hR] at he
  have hc : volume (closedBall x R) = volume (ball x R) := by
    rcases hd with rfl | rfl <;> simp
  have hn : 0 ≤ unitBallVolume d * R ^ d :=
    mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hR d)
  simp only [measureReal_def, hc, he, ENNReal.ofReal_lt_top,
    ENNReal.toReal_ofReal hn, and_self]

end Curvature
