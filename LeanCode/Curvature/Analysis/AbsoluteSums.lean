import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Absolute convergence from finite-subset bounds

Part 2, Lemma 9.7 (`st:xb-009:absolute-sums`). Summability uses the
filter of all finite subsets of the arbitrary index type.
-/

namespace Curvature

theorem absolute_sums {ι : Type*} (z : ι → ℂ) {M : ℝ}
    (h : ∀ s : Finset ι, ∑ i ∈ s, ‖z i‖ ≤ M) :
    Summable (fun i => ‖z i‖) ∧ Summable z ∧ ‖∑' i, z i‖ ≤ M := by
  have ha := summable_of_sum_le (f := fun i => ‖z i‖) (fun _ => norm_nonneg _) h
  exact ⟨ha, ha.of_norm, (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_of_sum_le h)⟩

end Curvature
