import Curvature.Elliptic.ScalarChart.Inverse.Euclidean

/-!
# Euclidean constants for the Hessian estimates

Part 17, `st:fd172-1:hessian-constants`. The second derivatives are measured in the Euclidean
norm of the ordered array, and the factor `√3` accounts for contraction by a matrix measured
in operator norm.
-/

open MeasureTheory
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.ReferenceLapse

open Elliptic (CZ.C CZ.one_le_C)
open Elliptic.ScalarChart.Inverse (hess lap second_derivatives)

/-- The exponents `3/2`, `2`, `3` and `42/13`. -/
def hessianExponents : Set ℝ := {3/2,2,3,42/13}

theorem one_lt_exponent {p : ℝ} (hp : p ∈ hessianExponents) : 1 < p := by
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

/-- **Definition `st:fd172-1:hessian-constants`.** -/
def Admissible (M : ℝ → ℝ) : Prop :=
  ∀ p ∈ hessianExponents, 1 ≤ M p ∧ ∀ v : Elliptic.Field ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
    eLpNorm (hess v) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (M p / √3) * eLpNorm (lap v) (ENNReal.ofReal p) volume

/-- The constants fixed for the common numerical tolerances. -/
def Mₚ (p : ℝ) : ℝ := 1 + √3 * CZ.C p

theorem admissible : Admissible Mₚ := by
  intro p hp
  have hc := CZ.one_le_C p
  have hs : 0 < √(3:ℝ) := by positivity
  refine ⟨le_add_of_nonneg_right (by positivity), fun v hv hk => ?_⟩
  refine (second_derivatives hv hk (one_lt_exponent hp)).trans ?_
  gcongr
  rw [Mₚ, le_div_iff₀ hs]
  linarith

end Curvature.ReferenceLapse
