import Curvature.Initial.Continuity.Parameters.Conclusion
import Curvature.Parabolic.Continuation.Windows

/-!
# Parameter regularity of incoming maximal graphs

Lemma 53.31 (`st:fd067-2:parameters`). The joint representative
is the one from the supplied maximal graph at each parameter. Its
weighted estimates persist on a longer common strip around each
compact set of parameters.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity.Parameters.Family
open Parabolic
open Parabolic.Graph (Plane)
open Curvature.Parabolic.Pointwise (strip)

theorem regularity (F : Family) :
    ContDiffOn ℝ ∞ F.value (strip (-2) 2 F.Λ) ∧ Bounds F.Λ 2 F.value ∧
    (∀ K : Set Plane, IsCompact K → K ⊆ F.Λ → F.Extension K) ∧
    ∀ l ∈ F.Λ, ∀ y, ContDiffAt ℝ ∞ F.value (l,2,y) := by
  have ha := Continuation.Windows.restart F.dataSet
  have h := F.original ha
  exact ⟨h.smooth,bounds h,fun _ hk hK => F.longer ha hk hK,
    fun l hl => F.terminal l (F.longer ha isCompact_singleton (singleton_subset_iff.mpr hl))⟩

end Curvature.Initial.Continuity.Parameters.Family
