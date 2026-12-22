import Mathlib.Topology.Compactness.Lindelof

/-!
# Extracting a countable open subcover

Lemma `st:xb-008:countable-subcover` applies to arbitrary index
types and includes the empty space.
-/

open Set TopologicalSpace

namespace Curvature

theorem countable_subcover {X ι : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (he : (⋃ i, U i) = univ) :
    ∃ J : Set ι, J.Countable ∧ (⋃ i ∈ J, U i) = univ := by
  obtain ⟨J,hJ,h⟩ := isLindelof_univ.elim_countable_subcover U ho he.symm.subset
  exact ⟨J,hJ,eq_univ_of_univ_subset h⟩

end Curvature
