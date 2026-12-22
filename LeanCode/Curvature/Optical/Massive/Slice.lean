import Curvature.Optical.Massive.Slice.Uniform

/-!
# The two massive operators on a slice and the bulk estimate

Propositions `st:a16-massive:slice` and `st:a16-massive:besov`.
The smallness threshold, both signs, the graph and regularity
constants are fixed simultaneously for the two original blocks.
The bulk statement is applied to those same positive shifts.
-/

namespace Curvature.Optical.Massive.Slice

open Sharp (Cutoff)

variable (χ : Cutoff) {C₀ : ℝ} (h₀ : 1 ≤ C₀)
include χ h₀

theorem supply_both : Transfer.SupplyBoth C₀ :=
  both χ h₀ (fun _ => chart_bounds χ h₀ clifford₁) (fun _ => chart_bounds χ h₀ clifford₂)

theorem operators : Transfer.Slices C₀ := Transfer.uniform_slices (supply_both χ h₀)

theorem besov : Transfer.Families χ C₀ := Transfer.uniform_besov χ (supply_both χ h₀)

end Curvature.Optical.Massive.Slice
