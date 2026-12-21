import Curvature.Measure.BallVolume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean balls in the Cartesian product

Part 7, `st:xb-035:cartesian-ball-volume`. The coordinate carrier uses
product Lebesgue measure. Its Euclidean distance is transported through
the square-sum identification.
-/

open MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.CartesianBall

abbrev X := Fin 3 → ℝ

def ball (x : X) (r : ℝ) : Set X :=
  {y | √(∑ i, (y i - x i)^2) < r}

theorem preimage (x : X) (r : ℝ) :
    ball x r = WithLp.toLp 2 ⁻¹' Metric.ball (WithLp.toLp 2 x) r := by
  ext y
  simp only [ball, mem_setOf_eq, mem_preimage, Metric.mem_ball, EuclideanSpace.dist_eq,
    Real.dist_eq, sq_abs]

/-- The factor arrangement is explicit on the Cartesian function space. -/
theorem volume_eq (x : X) {r : ℝ} (hr : 0 ≤ r) :
    let μ := Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
    MeasurableSet (ball x r) ∧ μ (ball x r) < ∞ ∧
      μ (ball x r) = ENNReal.ofReal (4 * π / 3 * r^3) ∧
      (μ (ball x r)).toReal = 4 * π / 3 * r^3 := by
  intro μ
  have hp : MeasurePreserving (@WithLp.toLp 2 X) μ volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have he : μ (ball x r) = ENNReal.ofReal (4 * π / 3 * r^3) := by
    rw [preimage, hp.measure_preimage measurableSet_ball.nullMeasurableSet,
      (ball_volume_two_three (Or.inr rfl) (WithLp.toLp 2 x) r).1,
      unitBallVolume_three, max_eq_left hr]
  exact ⟨by rw [preimage]; exact hp.measurable measurableSet_ball,
    he.trans_lt ENNReal.ofReal_lt_top, he,
    by rw [he, ENNReal.toReal_ofReal (by positivity)]⟩

end Curvature.CartesianBall
