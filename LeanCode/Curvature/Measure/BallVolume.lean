import Curvature.Sobolev.Fourier
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Euclidean ball volumes for all real radii

Part 3, Remark 11.1, item B12. These formulas are also used in
Lemma 11.18. They include the empty balls of nonpositive radius.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real

noncomputable section

namespace Curvature

open Sobolev

def unitBallVolume (d : ℕ) := volume.real (ball (0 : Domain d) 1)

theorem unitBallVolume_two : unitBallVolume 2 = π := by
  simp [unitBallVolume, measureReal_def, EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_ofReal Real.pi_pos.le]

theorem unitBallVolume_three : unitBallVolume 3 = 4 * π / 3 := by
  simp [unitBallVolume, measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  ring

theorem ball_volume_two_three {d : ℕ} (hd : d = 2 ∨ d = 3) (c : Domain d) (a : ℝ) :
    volume (ball c a) = ENNReal.ofReal (unitBallVolume d * max a 0 ^ d) ∧
    (volume : Measure (Domain d)).completion (ball c a : Set (Domain d)) =
      ENNReal.ofReal (unitBallVolume d * max a 0 ^ d) ∧
    (0 < a → 0 < volume (ball c a)) := by
  suffices hh : volume (ball c a) = ENNReal.ofReal (unitBallVolume d * max a 0 ^ d) from
    ⟨hh, hh, fun ha ↦ measure_ball_pos _ _ ha⟩
  have hx : ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by simp
  rcases hd with rfl | rfl
  · rw [unitBallVolume_two, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow (le_max_right _ _), hx, EuclideanSpace.volume_ball_fin_two, mul_comm]
  · rw [unitBallVolume_three, mul_comm 4 π, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (le_max_right _ _), hx, EuclideanSpace.volume_ball_fin_three, mul_comm]

end Curvature
