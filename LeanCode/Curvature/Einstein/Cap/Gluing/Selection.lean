import Mathlib.Topology.Separation.Regular

/-!
# Gluing agreeing germs at a compact set

For `st:einstein-b:cap-matching:same-side`, choose a finite subcover by
smaller open sets with closure inside the given domains. At each point
of the compact set a patch either has closure missing the point, or
agrees nearby with the germ there. This permits any choice among the
covering patches on a sufficiently small neighbourhood.
-/

open Filter Set
open scoped Topology

namespace Curvature.Einstein.Cap

theorem select_germs {N M P : Type*} [TopologicalSpace M] [RegularSpace M]
    [LocallyCompactSpace M] (j : N → M) {K : Set N} (hc : IsCompact (j '' K)) (hn : K.Nonempty)
    (U : N → Set M) (ho : ∀ p, IsOpen (U p)) (hp : ∀ p, j p ∈ U p)
    (f : N → M → P) (he : ∀ p ∈ K, ∀ q, j p ∈ U q → f q =ᶠ[𝓝 (j p)] f p) :
    ∃ g : M → P, ∀ p ∈ K, g =ᶠ[𝓝 (j p)] f p := by
  classical
  choose V hv hvp hsub _ using fun p => exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := j p)) (ho p) (singleton_subset_iff.mpr (hp p))
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover V hv (by
    rintro _ ⟨p,_,rfl⟩
    exact mem_iUnion.mpr ⟨p,hvp p (mem_singleton _)⟩)
  obtain ⟨p₀,_⟩ := hn
  let g (x : M) := if h : ∃ q ∈ s, x ∈ V q then f h.choose x else f p₀ x
  refine ⟨g,fun p hpk => ?_⟩
  have hag : ∀ᶠ x in 𝓝 (j p), ∀ q ∈ s, x ∈ V q → f q x = f p x := by
    refine s.eventually_all.mpr fun q _ => ?_
    by_cases h : j p ∈ closure (V q)
    · exact (he p hpk q (hsub q h)).mono fun _ he' _ => he'
    · exact (isClosed_closure.isOpen_compl.eventually_mem h).mono
        fun _ hx hx' => (hx (subset_closure hx')).elim
  obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp (hs (mem_image_of_mem j hpk))
  filter_upwards [hag,(hv i).mem_nhds hpi] with x hx hxi
  have hm : ∃ q ∈ s, x ∈ V q := ⟨i,hi,hxi⟩
  exact (dif_pos hm).trans (hx _ hm.choose_spec.1 hm.choose_spec.2)

end Curvature.Einstein.Cap
