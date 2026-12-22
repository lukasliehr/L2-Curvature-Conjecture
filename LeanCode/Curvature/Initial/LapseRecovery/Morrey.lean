import Curvature.Sobolev.Morrey.Smooth
import Curvature.Parabolic.GraphSetting.Coordinates

/-!
# A uniform plane bound for smooth slices

The smooth Morrey estimate applies directly to the pointwise
representative, also at the two endpoint leaves.
-/

open MeasureTheory
open scoped ENNReal Real ContDiff
noncomputable section

namespace Curvature.Initial.LapseRecovery
open Parabolic.Graph (Plane)
open Sobolev (classicalGradient)

def planeCost : ℝ := max 1 (max (Sobolev.Morrey.unitVolume 2 ^ (-1/4:ℝ))
  (Sobolev.Morrey.constant 2 4))

theorem planeCost_one : 1 ≤ planeCost := le_max_left _ _

theorem plane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Plane → E}
    (hF : ContDiff ℝ 1 F) (y : Plane) :
    ‖F y‖ₑ ≤ ENNReal.ofReal planeCost *
      (eLpNorm F 4 volume + eLpNorm (classicalGradient F) 4 volume) := by
  have hh := Sobolev.Morrey.smooth_sup hF (by norm_num : ((2:ℕ):ℝ) < 4) y
  rw [ENNReal.ofReal_ofNat] at hh
  rw [mul_add]
  exact hh.trans (add_le_add
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))) _))

theorem planar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F : Plane → E}, ContDiff ℝ 1 F → ∀ y, ‖F y‖ₑ ≤
      ENNReal.ofReal C * (eLpNorm F 4 volume + eLpNorm (classicalGradient F) 4 volume) :=
  ⟨planeCost,planeCost_one,fun hF => plane hF⟩

end Curvature.Initial.LapseRecovery
