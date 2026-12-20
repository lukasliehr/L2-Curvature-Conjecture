import Curvature.Harmonic.Chart

/-!
# Transporting compactly supported tests by approximation charts

For `st:fm019-3:euclidean-data` and `st:fd019-3:gluing`, use one formula
on a manifold and in the Euclidean limit. Only the image of the small
ball enters the definition. Compactness puts the entire topological
support inside the open chart, including its boundary points.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.Approximation

local notation "I" => 𝓘(ℝ, X)

variable {M E : Type*} [TopologicalSpace M] {χ : OpenPartialHomeomorph M X}
    {x : M} {s : ℝ} {y : X} {φ : X → E}

section Zero
variable [Zero E]

/-- Pull a coordinate test back by χ on the image of the radius s ball
under the inverse chart, and set it to zero elsewhere. -/
def extend (χ : OpenPartialHomeomorph M X) (s : ℝ) (φ : X → E) : M → E :=
  (χ.symm '' ball 0 s).indicator (φ ∘ χ)

theorem extend_of_mem (hx : x ∈ χ.symm '' ball 0 s) : extend χ s φ x = φ (χ x) :=
  indicator_of_mem hx _

theorem extend_of_notMem (hx : x ∉ χ.symm '' ball 0 s) : extend χ s φ x = 0 :=
  indicator_of_notMem hx _

/-- On the full chart source the test vanishes automatically beyond
the small ball. No assumption on the chart's values off its source is used. -/
theorem extend_source (hs : tsupport φ ⊆ ball 0 s) (hx : x ∈ χ.source) :
    extend χ s φ x = φ (χ x) := by
  by_cases h : x ∈ χ.symm '' ball 0 s
  · exact extend_of_mem h
  · have hn : χ x ∉ tsupport φ := fun h' => h ⟨χ x,hs h',χ.left_inv hx⟩
    rw [extend_of_notMem h,image_eq_zero_of_notMem_tsupport hn]

theorem extend_symm (hs : tsupport φ ⊆ ball 0 s) (hy : y ∈ χ.target) :
    extend χ s φ (χ.symm y) = φ y := by
  rw [extend_source hs (χ.map_target hy),χ.right_inv hy]

theorem extend_zero (ht : ball 0 s ⊆ χ.target) (hx : x ∉ χ.symm '' tsupport φ) :
    extend χ s φ x = 0 := by
  by_cases h : x ∈ χ.symm '' ball 0 s
  · rw [extend_of_mem h]
    obtain ⟨z,hz,rfl⟩ := h
    rw [χ.right_inv (ht hz)]
    exact image_eq_zero_of_notMem_tsupport fun h' => hx ⟨z,h',rfl⟩
  · exact extend_of_notMem h

theorem extend_support (ht : ball 0 s ⊆ χ.target) (hs : tsupport φ ⊆ ball 0 s) :
    Function.support (extend χ s φ) = χ.symm '' Function.support φ := by
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ χ.symm '' ball 0 s
    · obtain ⟨z,hz,rfl⟩ := h
      refine ⟨z,?_,rfl⟩
      rwa [Function.mem_support,extend_symm hs (ht hz)] at hx
    · exact (hx (extend_of_notMem h)).elim
  · rintro ⟨z,hz,rfl⟩
    rw [Function.mem_support,extend_symm hs (ht (hs (subset_tsupport _ hz)))]
    exact hz

/-- Scalar components of a vector test commute with extension by zero. -/
theorem extend_comp {F : Type*} [Zero F] (χ : OpenPartialHomeomorph M X) (s : ℝ)
    (φ : X → E) {L : E → F} (hL : L 0 = 0) :
    extend χ s (L ∘ φ) = L ∘ extend χ s φ := by
  funext x
  by_cases hx : x ∈ χ.symm '' ball 0 s
  · rw [Function.comp_apply,extend_of_mem hx,extend_of_mem hx]; rfl
  · rw [Function.comp_apply,extend_of_notMem hx,extend_of_notMem hx,hL]

theorem extend_tsupport [T2Space M] (ht : ball 0 s ⊆ χ.target)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 s) :
    tsupport (extend χ s φ) = χ.symm '' tsupport φ := by
  have hc : ContinuousOn χ.symm (tsupport φ) := χ.symm.continuousOn.mono (hs.trans ht)
  apply Subset.antisymm
  · exact closure_minimal (Function.support_subset_iff'.mpr fun _ hx => extend_zero ht hx)
      (IsCompact.image_of_continuousOn hk hc).isClosed
  · unfold tsupport
    rw [extend_support ht hs]
    exact hc.image_closure

theorem extend_compact [T2Space M] (ht : ball 0 s ⊆ χ.target)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 s) :
    HasCompactSupport (extend χ s φ) := by
  change IsCompact (tsupport _)
  rw [extend_tsupport ht hk hs]
  exact IsCompact.image_of_continuousOn hk (χ.symm.continuousOn.mono (hs.trans ht))

end Zero

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness across the boundary of the chart follows from the
inclusion of the closed support in its source. -/
theorem extend_contMDiff [T2Space M] [ChartedSpace X M] [IsManifold I ∞ M]
    (hχ : χ ∈ maximalAtlas I ∞ M) (ht : ball 0 s ⊆ χ.target)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 s) :
    ContMDiff I 𝓘(ℝ, E) ∞ (extend χ s φ) := by
  refine contMDiff_of_tsupport fun x hx => ?_
  rw [extend_tsupport ht hk hs] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have hm := χ.map_target (ht (hs hy))
  have he : EqOn (extend χ s φ) (φ ∘ χ) χ.source := fun _ h => extend_source hs h
  exact (hφ.contMDiff.contMDiffAt.comp _ (contMDiffAt_of_mem_maximalAtlas hχ hm)).congr_of_eventuallyEq
    (he.eventuallyEq_of_mem (χ.open_source.mem_nhds hm))

/-- The limit chart h runs from local coordinates to Euclidean space.
Its target may be any open set. -/
theorem extend_contDiff {h : OpenPartialHomeomorph X X}
    (hh : ContDiffOn ℝ ∞ h h.source) (hi : ContDiffOn ℝ ∞ h.symm h.target)
    (ht : ball 0 s ⊆ h.source)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 s) :
    ContDiff ℝ ∞ (extend h.symm s φ) := by
  have ha : h.symm ∈ maximalAtlas I ∞ X :=
    h.symm.mem_maximalAtlas_of_contMDiffOn hi.contMDiffOn hh.contMDiffOn
  exact (extend_contMDiff ha ht hφ hk hs).contDiff

end Curvature.Harmonic.Approximation
