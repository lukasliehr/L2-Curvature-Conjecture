import Curvature.Green.Capacity.Core
import Curvature.Analysis.Partition

/-!
# A finite partition with one function for each end

For `sc:green:AE-Sobolev`, cover a smaller compact core by charts
with compact closure away from the closed outer tails. Adjoin the
open ends and take a smooth partition on the whole manifold. Only
the designated member can be nonzero on each outer tail.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
open Capacity
local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {N : ℕ} {R₀ Λ : ℝ} (A : AEEnds hg N R₀ Λ)

namespace AEEnds

def core := endCore A.chart (4*(R₀+1))
def smallCore := endCore A.chart (3*(R₀+1))
def buffer := (⋃ i, closedTail (A.chart i) (4*(R₀+1)))ᶜ
def outer (i : Fin N) := endTail (A.chart i) (2*(R₀+1))

theorem core_compact : IsCompact A.core := A.compact _ (by linarith [A.radius])
theorem small_compact : IsCompact A.smallCore := A.compact _ (by linarith [A.radius])

theorem buffer_open : IsOpen A.buffer :=
  (isClosed_iUnion_of_finite fun i => (A.closed_tail hg i
    (show R₀ < 4*(R₀+1) by linarith [A.radius])).1).isOpen_compl

theorem small_buffer : A.smallCore ⊆ A.buffer := by
  intro p hp hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hx
  exact hp (mem_iUnion.mpr ⟨i,hi,lt_of_lt_of_le (by linarith [A.radius]) hx⟩)

theorem buffer_core : A.buffer ⊆ A.core := by
  intro p hp hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hx
  exact hp (mem_iUnion.mpr ⟨i,hi,le_of_lt hx⟩)

theorem chart_cover :
    ∃ (s : Finset A.smallCore) (P : s → Patch g),
      (∀ i, (P i).cap ⊆ A.buffer) ∧ A.smallCore ⊆ ⋃ i, (P i).region := by
  choose Q hQ hB using fun x : A.smallCore =>
    patch_inside hg A.buffer_open (A.small_buffer x.property)
  obtain ⟨s,hs⟩ := A.small_compact.elim_finite_subcover (fun x => (Q x).region)
    (fun x => (Q x).isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hQ _⟩)
  refine ⟨s,fun i => Q i.val,fun i => hB i.val,?_⟩
  intro x hx
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hu⟩

end AEEnds

namespace Capacity

/-- Arbitrary admissible choices of partition, charts, and comparisons.
Only the end labels are fixed by the given geometric structure. -/
structure Partition (A : AEEnds hg N R₀ Λ) (ι : Type*) [Fintype ι] where
  ρ : ι ⊕ Fin N → M → ℝ
  regular : ∀ i, ContMDiff I ℝ₀ ∞ (ρ i)
  nonneg : ∀ i x, 0 ≤ ρ i x
  sum : ∀ x, ∑ i, ρ i x = 1
  chart : ι ⊕ Fin N → OpenPartialHomeomorph M X
  atlas : ∀ i, chart i ∈ maximalAtlas I ∞ M
  scale : ι ⊕ Fin N → ℝ
  comparison : ∀ i, Comparison g (chart i) (tsupport (ρ i)) (scale i)
  inside : ∀ j, tsupport (ρ (.inl j)) ⊆ A.core
  outside : ∀ j, tsupport (ρ (.inr j)) ⊆ A.outer j
  one : ∀ j x, x ∈ closedTail (A.chart j) (4*(R₀+1)) → ρ (.inr j) x = 1

namespace Partition

variable {ι : Type*} [Fintype ι] (P : ι → Patch g)

def cover : ι ⊕ Fin N → Set M := Sum.elim (fun i => (P i).region) A.outer

omit [Fintype ι] in
theorem cover_open (i : ι ⊕ Fin N) : IsOpen (cover A P i) := by
  cases i with
  | inl i => exact (P i).isOpen
  | inr i => exact endTail_open _ _

omit [Fintype ι] in
theorem cover_all (hs : A.smallCore ⊆ ⋃ i, (P i).region) :
    univ ⊆ ⋃ i, cover A P i := by
  intro x _
  by_cases hx : x ∈ A.smallCore
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
    exact mem_iUnion.mpr ⟨.inl i,hi⟩
  · obtain ⟨i,hi,hr⟩ := mem_iUnion.mp (notMem_compl_iff.mp hx)
    have h : 3*(R₀+1) < ‖A.chart i x‖ := hr
    exact mem_iUnion.mpr ⟨.inr i,hi,show 2*(R₀+1) < ‖A.chart i x‖ by linarith [A.radius]⟩

omit [Fintype ι] in
theorem separated (hb : ∀ i, (P i).cap ⊆ A.buffer) (j : Fin N)
    (x : M) (hx : x ∈ closedTail (A.chart j) (4*(R₀+1))) (i : ι ⊕ Fin N) (hn : i ≠ .inr j) :
    x ∉ cover A P i := by
  intro h
  cases i with
  | inl i => exact hb i ((P i).subset h) (mem_iUnion.mpr ⟨j,hx⟩)
  | inr i => exact Set.disjoint_left.mp (A.disjoint (fun he => hn (congrArg Sum.inr he))) h.1 hx.1

theorem choose (hb : ∀ i, (P i).cap ⊆ A.buffer)
    (hs : A.smallCore ⊆ ⋃ i, (P i).region) : Nonempty (Partition A ι) := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace X M
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (cover A P) (cover_open A P) (cover_all A P hs)
  have he (x : M) : ∑ i, f i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ x)
  refine ⟨⟨fun i => f i,fun i => (f i).contMDiff,f.nonneg,he,
    Sum.elim (fun i => (P i).chart) A.chart,?_,
    Sum.elim (fun i => (P i).Λ) (fun _ => Λ),?_,?_,fun i => hf _,?_⟩⟩
  · intro i
    cases i with
    | inl i => exact (P i).atlas
    | inr i => exact A.atlas i
  · intro i
    cases i with
    | inl i => exact (P i).comparison.mono ((hf _).trans (P i).subset)
    | inr i => exact (A.comparison i).mono ((hf _).trans inter_subset_left)
  · intro i
    exact (hf _).trans ((P i).subset.trans ((hb i).trans A.buffer_core))
  · intro j x hx
    refine Eq.trans (Finset.sum_eq_single (s := Finset.univ) (f := fun i => f i x) (Sum.inr j : ι ⊕ Fin N) ?_ ?_).symm (he x)
    · exact fun i _ hn => image_eq_zero_of_notMem_tsupport
        (mt (fun h => hf i h) (separated A P hb j x hx i hn))
    · exact fun h => (h (Finset.mem_univ _)).elim

end Partition
end Capacity

namespace AEEnds

theorem partition : ∃ s : Finset A.smallCore, Nonempty (Partition A s) := by
  obtain ⟨s,P,hb,hs⟩ := A.chart_cover
  exact ⟨s,Partition.choose A P hb hs⟩

end AEEnds
end Curvature.Green
