import Curvature.Extension.Selection
import Curvature.Extension.Classical.Residual.Smooth
import Curvature.Extension.Radial.RightInverse.Representation

/-!
# Common numerical bounds for the coupled selection

`st:classical-extension:map` and `st:classical-extension:selection`. The
three maps use the same sequence of positive bounds. The choice of the
operator bound uses only the fixed transition, before any input.
-/

open Filter Metric Set Curvature.Extension.Selection
open scoped ContDiff
noncomputable section

namespace Curvature.Extension.Classical

open scoped Curvature.Extension.Radial.RightInverse

namespace Residual
attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

theorem Regular.mapBounds {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {r : ℝ} (hf : Regular r f) :
    ∃ B, MapBounds f r B := by
  obtain ⟨B,hB⟩ := hf.jets
  exact ⟨B,hf.smooth,hf.zero,fun j _ => hB j⟩

private theorem enlarge {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {r : ℝ} {M M' : ℕ → ℝ}
    (hf : MapBounds f r M) (h : ∀ i, M i ≤ M' i) : MapBounds f r M' :=
  ⟨hf.smooth,hf.zero,fun i hi x hx => (hf.deriv i hi x hx).trans (h i)⟩

theorem common_bounds : ∃ M : ℕ → ℝ, (∀ i, 1 ≤ M i) ∧ MapBounds J τ M ∧
    MapBounds Phi τ M ∧ MapBounds F τ M := by
  obtain ⟨A,hA⟩ := regular_J.mapBounds
  obtain ⟨B,hB⟩ := regular_Phi.mapBounds
  obtain ⟨C,hC⟩ := regular_F.mapBounds
  exact ⟨fun i => max 1 (max (A i) (max (B i) (C i))), fun _ => le_max_left _ _,
    enlarge hA (fun _ => le_max_of_le_right (le_max_left _ _)),
    enlarge hB (fun _ => le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
    enlarge hC (fun _ => le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩

end Residual

namespace Low

theorem operator_bound (χ : Radial.Transition) : ∃ K : ℝ, 1 ≤ K ∧ OperatorBounds (Radial.Q χ) K := by
  obtain ⟨A,hA⟩ := Radial.Q_bounded χ
  refine ⟨max 1 (A 0), le_max_left _ _, Radial.Q_smooth χ, Radial.Q_bounded χ, fun p => ?_⟩
  have he := hA 0 p (mem_univ _)
  rw [norm_iteratedFDeriv_zero] at he
  exact he.trans (le_max_right _ _)

end Low
end Curvature.Extension.Classical
