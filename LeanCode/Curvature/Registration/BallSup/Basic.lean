import Curvature.Measure.BallVolume
import Curvature.Harmonic.Volume

/-!
# The scalar sup constant on a ball

Lemma 32.16 (`st:fm034-2:ball-sup`). The volume in the constant
uses the half-radius ball in Euclidean three-space.
-/

open MeasureTheory Metric Set
open scoped Real
noncomputable section

namespace Curvature.Registration.BallSup
open Harmonic (X)

def H (R : ℝ) := (volume (ball (0:X) (R/2))).toReal ^ (-(1:ℝ)/4) * max 1 (8*R)

theorem volume_eq {r : ℝ} (hr : 0 < r) :
    (volume (ball (0:X) r)).toReal = 4 * π * r ^ 3 / 3 := by
  rw [(ball_volume_two_three (Or.inr rfl) (0:X) r).1,unitBallVolume_three,max_eq_left hr.le,
    ENNReal.toReal_ofReal (by positivity)]
  ring

theorem volume_pos {r : ℝ} (hr : 0 < r) : 0 < (volume (ball (0:X) r)).toReal := by
  rw [volume_eq hr]
  positivity

theorem H_pos {R : ℝ} (hR : 0 < R) : 0 < H R :=
  mul_pos (Real.rpow_pos_of_pos (volume_pos (half_pos hR)) _)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

end Curvature.Registration.BallSup
