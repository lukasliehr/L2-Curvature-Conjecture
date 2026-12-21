import Curvature.Geometry.HarmonicBackground.Topology
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Precompact chart neighbourhoods and a countable chart cover

For `st:fm208-1:chart-cover`, the model with corners is locally compact
because its model vector space is finite-dimensional. Restricting the
chart on the manifold preserves its membership in the smooth atlas.
-/

open Filter Set IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Curvature.Registration

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    {χ : OpenPartialHomeomorph M H} {p : M}

theorem precompact_chart (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ χ.source ∧
      χ.restr U ∈ maximalAtlas I ∞ M ∧ (χ.restr U).source = U := by
  letI := I.locallyCompactSpace
  letI := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K,hK,hpK,hsub⟩ := exists_compact_subset χ.open_source hp
  have hc : closure (interior K) ⊆ K := closure_minimal interior_subset hK.isClosed
  refine ⟨interior K,isOpen_interior,hpK,hK.of_isClosed_subset isClosed_closure hc,
    hc.trans hsub,restr_mem_maximalAtlas (contDiffGroupoid ∞ I) hχ isOpen_interior,?_⟩
  rw [OpenPartialHomeomorph.restr_source,isOpen_interior.interior_eq,
    inter_eq_self_of_subset_right (interior_subset.trans hsub)]

/-- The selected indices are points of the original manifold. This form
also covers the empty manifold. -/
theorem countable_chart_cover [SecondCountableTopology M] (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] :
    ∃ (s : Set M) (U : M → Set M), s.Countable ∧ (⋃ p ∈ s, U p) = univ ∧
      ∀ p : M, IsOpen (U p) ∧ p ∈ U p ∧ IsCompact (closure (U p)) ∧
        closure (U p) ⊆ (chartAt H p).source ∧
        (chartAt H p).restr (U p) ∈ maximalAtlas I ∞ M ∧
        ((chartAt H p).restr (U p)).source = U p := by
  choose U hu using fun p : M =>
    precompact_chart (chart_mem_maximalAtlas (I := I) p) (mem_chart_source H p)
  obtain ⟨s,hs,hc⟩ := HarmonicBackground.second_countable_cover (K := univ) U
    (fun p => (hu p).1) (fun p _ => mem_iUnion.mpr ⟨p,(hu p).2.1⟩)
  exact ⟨s,U,hs,eq_univ_of_univ_subset hc,hu⟩

end Curvature.Registration
