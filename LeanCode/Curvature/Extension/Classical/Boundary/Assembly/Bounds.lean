import Curvature.Extension.Classical.Boundary.Assembly.Fields
import Curvature.Extension.Classical.Boundary.Composition

/-!
# Summing the multi-index estimates

Every partial is read in its sorted coordinate order. The norms on the
two target spaces retain the full weighted ordered jets of low order.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Residual Low Weighted
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 350000

variable {c : Choices} {K : ℝ} {M : ℕ → ℝ} {s : Param → Correction}

theorem pathSum_bound (h : Estimates c K M) (b : Branch c K M s) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ d : Data, d.δ.toReal ≤ 1 →
      d.seedClass c ∈ closedBall 0 (threshold τ K M) → ∀ m,
      pathSum c d s m ≤ C m * (d.D m).toReal := by
  choose L hL hl using orbit_bounds h b
  refine ⟨fun m => 1 + Fintype.card (JetIndex m) * (2 * L m), fun m => ?_, ?_⟩
  · have := hL m
    positivity
  intro d hd hp m
  have he (n : ℕ) (hn : n ≤ m) :
      ‖iteratedFDeriv ℝ n (correctionPath c d s) 0‖ + ‖iteratedFDeriv ℝ n (joinedPath c d s) 0‖ ≤
        2 * L m * (d.D m).toReal := by
    obtain ⟨ha,hb⟩ := hl m d hd hp n hn
    linarith
  refine (combined_path_sum (Y := Correction) (Z := P)
    (G := correctionPath c d s) (F := joinedPath c d s) he).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ENNReal.toReal_nonneg

end Curvature.Extension.Classical.Boundary
