import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Gluing overlapping Borel measures

Part 4, Lemma 19.22 (`st:fm021-2:chart-density`). The cover is arbitrary.
A countable subcover is used only to construct the measure. The result
agrees with every member of the original family, and is unique.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Curvature

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {U : ι → Set M}

omit [MeasurableSpace M] [BorelSpace M] in
theorem countable_open_cover [Nonempty M] (ho : ∀ i, IsOpen (U i))
    (hc : ⋃ i, U i = univ) : ∃ k : ℕ → ι, ⋃ n, U (k n) = univ := by
  obtain ⟨A, ha, he⟩ := isOpen_iUnion_countable U ho
  have hn : A.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn] at he
    simp [hc] at he
    exact Set.univ_nonempty.ne_empty he.symm
  obtain ⟨k, rfl⟩ := ha.exists_eq_range hn
  exact ⟨k, by simpa [hc] using he⟩

/-- Borel measures coincide if they give the same localized values on
each open set of a cover. This also applies to an empty space. -/
theorem measure_ext_of_open_cover (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    {μ ν : Measure M}
    (h : ∀ i A, MeasurableSet A → A ⊆ U i → μ A = ν A) : μ = ν := by
  obtain ⟨A, ha, he⟩ := isOpen_iUnion_countable U ho
  apply Measure.ext_of_biUnion_eq_univ ha (he.trans hc)
  intro i _
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  exact h i _ (hB.inter (ho i).measurableSet) inter_subset_right

/-- Glue the local measures by splitting a countable subcover into
disjoint Borel pieces in order of first membership. -/
theorem glue_open_measures (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    (ν : ι → Measure M)
    (h : ∀ i j A, MeasurableSet A → A ⊆ U i → A ⊆ U j → ν i A = ν j A) :
    ∃! μ : Measure M, ∀ i A, MeasurableSet A → A ⊆ U i → μ A = ν i A := by
  rcases isEmpty_or_nonempty M with hempty | hne
  · exact ⟨0, fun i A _ _ ↦ congrArg (fun m : Measure M ↦ m A) (Subsingleton.elim _ _),
      fun _ _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨k, hk⟩ := countable_open_cover ho hc
  let V := fun n ↦ U (k n)
  let D := disjointed V
  have hD (n) : MeasurableSet (D n) := MeasurableSet.disjointed
    (fun n ↦ (ho (k n)).measurableSet) n
  have hcover : ⋃ n, D n = univ := iUnion_disjointed.trans hk
  let μ := Measure.sum fun n ↦ (ν (k n)).restrict (D n)
  have he (i) (A : Set M) (hA : MeasurableSet A) (hAi : A ⊆ U i) : μ A = ν i A := by
    have hs := Measure.restrict_iUnion_apply (μ := ν i) (disjoint_disjointed V) hD hA
    rw [hcover, Measure.restrict_univ] at hs
    rw [hs, show μ = _ from rfl, Measure.sum_apply _ hA]
    refine tsum_congr fun n ↦ ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact h _ _ _ (hA.inter (hD n)) (inter_subset_right.trans (disjointed_subset V n))
      (inter_subset_left.trans hAi)
  exact ⟨μ, he, fun m hm ↦ measure_ext_of_open_cover ho hc
    fun i A hA hAi ↦ (hm i A hA hAi).trans (he i A hA hAi).symm⟩

omit [BorelSpace M] in
/-- Nullity may be checked on the members of an arbitrary open cover. -/
theorem measure_zero_of_open_cover (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    {μ : Measure M} {B : Set M} (h : ∀ i, μ (U i ∩ B) = 0) : μ B = 0 := by
  rcases isEmpty_or_nonempty M with hempty | hne
  · rw [eq_empty_of_isEmpty B, measure_empty]
  obtain ⟨k, hk⟩ := countable_open_cover ho hc
  have he := measure_iUnion_null (fun n ↦ h (k n))
  rwa [← iUnion_inter, hk, univ_inter] at he

end Curvature
