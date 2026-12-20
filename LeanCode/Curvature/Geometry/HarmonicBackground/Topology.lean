import Curvature.Geometry.LocalInverse
import Curvature.Analysis.ConvexPrimitive
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compactness, countable covers and gluing

`st:harmonic-a:bg-contraction`, `st:harmonic-a:bg-compact` and
`st:harmonic-a:bg-topology`. The finite gluing statement accepts maps
defined only on the closed pieces and includes the empty cover.
The inverse and Lebesgue-number conclusions are supplied by
`smoothLocalInverse_of_linearEquiv` and `lebesgue_number`.
-/

open Filter Metric Set TopologicalSpace
open scoped NNReal Topology

namespace Curvature.HarmonicBackground

theorem contraction {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {κ : ℝ≥0} {F : X → X} (hk : κ < 1) (hF : LipschitzWith κ F) :
    ∃! x : X, F x = x := by
  have h : ContractingWith κ F := ⟨hk,hF⟩
  exact ⟨h.fixedPoint F,h.fixedPoint_isFixedPt,fun _ hx => h.fixedPoint_unique hx⟩

theorem compact_ball {𝕜 : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (x : E) (r : ℝ) :
    IsCompact (closedBall x r) ∧ IsSeqCompact (closedBall x r) := by
  letI := FiniteDimensional.proper 𝕜 E
  exact ⟨isCompact_closedBall _ _,(isCompact_closedBall _ _).isSeqCompact⟩

theorem subsequence {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hK : IsCompact K) {x : ℕ → X} (hx : ∀ n, x n ∈ K) :
    ∃ p ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 p) :=
  hK.tendsto_subseq hx

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem closed_compact {K C : Set X} (hK : IsCompact K) (hC : IsClosed C) (h : C ⊆ K) :
    IsCompact C := hK.of_isClosed_subset hC h

theorem finite_cover {K : Set X} (hK : IsCompact K) (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (h : K ⊆ ⋃ i, U i) :
    ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i :=
  hK.elim_finite_subcover U ho h

theorem minimum {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {f : X → ℝ} (hf : ContinuousOn f K) : ∃ x ∈ K, ∀ y ∈ K, f x ≤ f y := by
  obtain ⟨x,hx,h⟩ := hK.exists_isMinOn hne hf
  exact ⟨x,hx,fun _ hy => h hy⟩

theorem countable_cover {K : Set X} (hK : IsLindelof K) (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (h : K ⊆ ⋃ i, U i) :
    ∃ t : Set ι, t.Countable ∧ K ⊆ ⋃ i ∈ t, U i :=
  hK.elim_countable_subcover U ho h

theorem second_countable_cover [SecondCountableTopology X] {K : Set X} (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (h : K ⊆ ⋃ i, U i) :
    ∃ t : Set ι, t.Countable ∧ K ⊆ ⋃ i ∈ t, U i :=
  countable_cover (HereditarilyLindelofSpace.isLindelof K) U ho h

theorem disjoint_open_countable [SeparableSpace X] {U : ι → Set X} {J : Set ι}
    (hd : J.PairwiseDisjoint U) (ho : ∀ i ∈ J, IsOpen (U i))
    (hne : ∀ i ∈ J, (U i).Nonempty) : J.Countable :=
  hd.countable_of_isOpen ho hne

theorem finite_pasting (s : Finset ι) (K : ι → Set X)
    (hc : ∀ i, IsClosed (K i)) {f : X → Y} (hf : ∀ i, ContinuousOn f (K i)) :
    ContinuousOn f (⋃ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf i).union_of_isClosed ih (hc i) (isClosed_biUnion_finset fun j _ => hc j)

theorem glue_closed [Finite ι] (K : ι → Set X) (hc : ∀ i, IsClosed (K i))
    (hcover : ⋃ i, K i = univ) (f : ∀ i, K i → Y) (hf : ∀ i, Continuous (f i))
    (he : ∀ i j x (hi : x ∈ K i) (hj : x ∈ K j), f i ⟨x,hi⟩ = f j ⟨x,hj⟩) :
    ∃! F : X → Y, Continuous F ∧ ∀ i (x : K i), F x = f i x := by
  classical
  letI := Fintype.ofFinite ι
  have hu (x : X) : ∃ i, x ∈ K i := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  choose i hi using hu
  let F (x : X) := f (i x) ⟨x,hi x⟩
  have hh (j) (x : K j) : F x = f j x := he _ _ _ _ _
  have hF (j) : ContinuousOn F (K j) := by
    rw [continuousOn_iff_continuous_restrict,show (K j).restrict F = f j from funext (hh j)]
    exact hf j
  refine ⟨F,⟨?_,hh⟩,fun G hG => funext fun x => hG.2 (i x) ⟨x,hi x⟩⟩
  simpa only [Finset.mem_univ, iUnion_true, hcover, continuousOn_univ] using
    finite_pasting Finset.univ K hc hF

end Curvature.HarmonicBackground
