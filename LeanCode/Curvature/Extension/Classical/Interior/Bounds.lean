import Curvature.Extension.Classical.Residual.Derivative
import Curvature.Extension.Classical.Low.Bounds

/-!
# Nonlinear estimates in the low spaces

The derivative at the origin vanishes. The corresponding Lipschitz bound
for the first derivative in `st:classical-extension:annulus-higher` holds
on the entire open residual ball.
-/

open Filter Metric Set Curvature.Extension.Selection
open scoped ContDiff
noncomputable section

namespace Curvature.Extension.Classical.Interior

open Residual
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

theorem N_bounds : ∃ M : ℕ → ℝ, (∀ i, 1 ≤ M i) ∧ ∀ i : ℕ, ∀ z ∈ ball (0 : Correction) τ,
    ‖iteratedFDeriv ℝ i N z‖ ≤ M i := by
  obtain ⟨A,hA⟩ := regular_N.jets
  exact ⟨fun i => max 1 (A i), fun _ => le_max_left _ _,
    fun i z hz => (hA i z hz).trans (le_max_right _ _)⟩

theorem N_deriv_bound : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ ball (0 : Correction) τ,
    ‖fderiv ℝ N z‖ ≤ C * ‖z‖ := by
  obtain ⟨M, hp, hm⟩ := N_bounds
  have hn : MapBounds N τ M := ⟨regular_N.smooth, regular_N.zero, fun n _ => hm n⟩
  refine ⟨M 2, zero_lt_one.trans_le (hp 2), fun z hz => ?_⟩
  have he := hn.first_difference hz
  rw [N_deriv_zero, sub_zero] at he
  exact he

end Curvature.Extension.Classical.Interior
