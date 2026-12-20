import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth cutoffs and finite partitions

The compact-neighbourhood argument works with boundary and dimension zero.
First enlarge the compact set within the covered region, then shrink the
cover to a common relatively compact open neighbourhood of the enlargement.
This ensures that every closed support is compact and contained in its
assigned open set.
-/

noncomputable section

open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff

namespace Curvature

/-- The increasing radial cutoff of `st:fm205-1:cutoffs`. -/
def radialCutoff {V : Type*} [NormedAddCommGroup V] (a b : ℝ) (x : V) : ℝ :=
  Real.smoothTransition ((‖x‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

/-- The prescribed formula is smooth also at the origin. -/
theorem radialCutoff_properties {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ ∞ (radialCutoff (V := V) a b) ∧
    (∀ x : V, radialCutoff a b x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x : V, ‖x‖ ≤ a → radialCutoff a b x = 0) ∧
    (∀ x : V, b ≤ ‖x‖ → radialCutoff a b x = 1) := by
  have hp : 0 < b ^ 2 - a ^ 2 := by nlinarith
  refine ⟨Real.smoothTransition.contDiff.comp
    (((contDiff_id.norm_sq ℝ).sub contDiff_const).div_const _),
    fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg x) hx 2)) hp.le
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hp, one_mul]
    exact sub_le_sub_right (pow_le_pow_left₀ (ha.trans hab).le hx 2) _

/-- `st:fm205-1:cutoffs`, second assertion, and `st:fm010-1:euclidean-cutoff`.
The argument uses no positive dimension assumption. The plateau contains
an open neighbourhood, and the empty set admits the zero function. -/
theorem euclidean_cutoff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ φ : V → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      (∃ W : Set V, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, φ x = 1) ∧
      (K = ∅ → φ = 0) := by
  by_cases hk : K = ∅
  · subst K
    exact ⟨0, contDiff_zero_fun, fun _ ↦ ⟨le_rfl, zero_le_one⟩, HasCompactSupport.zero,
      by simp, ⟨∅, isOpen_empty, Subset.rfl, by simp⟩, fun _ ↦ rfl⟩
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU h
  obtain ⟨φ, hφ, hφz, hφb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, V) hK.isClosed hKL (n := ⊤)
  have hs : tsupport φ ⊆ L := closure_minimal (Function.support_subset_iff'.mpr hφz) hL.isClosed
  obtain ⟨W, hw, hkw, hwφ⟩ := mem_nhdsSet_iff_exists.mp hφ
  exact ⟨φ, φ.contMDiff.contDiff, hφb, hL.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hLU, ⟨W, hw, hkw, fun _ hx ↦ hwφ hx⟩, fun he ↦ (hk he).elim⟩

/-- `st:fm006-1:finite-partition`. This holds for arbitrary open sets in
a finite-dimensional real manifold with corners. Coordinate domains in
the manuscript are one instance. The indices are chosen from the original
cover, which may itself be empty. -/
theorem finite_smooth_partition {J V H M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] (I : ModelWithCorners ℝ V H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {K : Set M} (hK : IsCompact K) (U : J → Set M) (ho : ∀ i, IsOpen (U i))
    (hU : K ⊆ ⋃ i, U i) :
    ∃ (N : ℕ) (idx : Fin N → J) (ρ : Fin N → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯),
      (K = ∅ → N = 0) ∧
      (∀ j x, ρ j x ∈ Icc (0 : ℝ) 1) ∧
      (∀ j, HasCompactSupport (ρ j) ∧ tsupport (ρ j) ⊆ U (idx j)) ∧
      (∀ x, ∑ j, ρ j x ≤ 1) ∧
      (∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, ∑ j, ρ j x = 1) := by
  classical
  by_cases hk : K = ∅
  · subst K
    exact ⟨0, Fin.elim0, Fin.elim0, fun _ ↦ rfl, fun j ↦ j.elim0,
      fun j ↦ j.elim0, by simp, ⟨∅, isOpen_empty, Subset.rfl, by simp⟩⟩
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK (isOpen_iUnion ho) hU
  obtain ⟨C, hC, hLC, _⟩ := exists_compact_between hL isOpen_univ (subset_univ L)
  let W := fun i ↦ U i ∩ interior C
  have hw (i : J) : IsOpen (W i) := (ho i).inter isOpen_interior
  have hLW : L ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hLU hx)
    exact mem_iUnion.mpr ⟨i, hi, hLC hx⟩
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover W hw hLW
  let idx : Fin t.card → J := fun j ↦ (t.equivFin.symm j).val
  have ht' : L ⊆ ⋃ j, W (idx j) := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨t.equivFin ⟨i, hi⟩, by simpa [idx] using hix⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hL.isClosed
    (fun j ↦ W (idx j)) (fun j ↦ hw _) ht'
  refine ⟨t.card, idx, ρ, fun he ↦ (hk he).elim,
    fun j x ↦ ⟨ρ.nonneg j x, ρ.le_one j x⟩, ?_, ?_,
    ⟨interior L, isOpen_interior, hKL, ?_⟩⟩
  · intro j
    exact ⟨hC.of_isClosed_subset (isClosed_tsupport _)
      (fun _ hx ↦ interior_subset (hρ j hx).2), fun _ hx ↦ (hρ j hx).1⟩
  · intro x
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_le_one x
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (interior_subset hx)

end Curvature
