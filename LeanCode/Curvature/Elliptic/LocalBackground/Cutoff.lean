import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compact cutoffs and closed subordinate supports

`st:xb-013:compact-cutoff` and item (1) of `st:green:background`.
Two compact neighbourhoods ensure that the partition plateaux are
open neighbourhoods of the initial set. The support conclusion is
about closed supports.
-/

open Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff

namespace Curvature.Elliptic.LocalBackground

variable {M : Type*} [TopologicalSpace M]

theorem sigma_compact [SecondCountableTopology M] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] : SigmaCompactSpace M := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

variable [T2Space M] [SigmaCompactSpace M]

theorem partition (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {J : Type*} {K : Set M} (hK : IsClosed K)
    (U : J → Set M) (ho : ∀ i, IsOpen (U i)) (h : K ⊆ ⋃ i, U i) :
    ∃ ρ : J → M → ℝ, (∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (ρ i)) ∧
      (∀ i x, ρ i x ∈ Icc (0:ℝ) 1) ∧ LocallyFinite (fun i => tsupport (ρ i)) ∧
      (∀ i, tsupport (ρ i) ⊆ U i) ∧ (∀ x ∈ K, ∑ᶠ i, ρ i x = 1) ∧
      ∀ x, ∑ᶠ i, ρ i x ≤ 1 := by
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) hK U ho h
  exact ⟨fun i => ρ i,fun i => (ρ i).contMDiff,fun i x => ⟨ρ.nonneg i x,ρ.le_one i x⟩,
    ρ.locallyFinite.closure,hρ,fun _ hx => ρ.sum_eq_one hx,ρ.sum_le_one⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem compact_cutoff {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (h : K ⊆ O) :
    ∃ χ : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨L,hL,hKL,hLO⟩ := exists_compact_between hK hO h
  obtain ⟨J,hJ,hKJ,hJL⟩ := exists_compact_between hK isOpen_interior hKL
  let U : Fin 2 → Set M := ![interior L, Jᶜ]
  have ho : ∀ i, IsOpen (U i) := by
    intro i
    fin_cases i
    · exact isOpen_interior
    · exact hJ.isClosed.isOpen_compl
  have hc : univ ⊆ ⋃ i, U i := by
    intro x _
    by_cases hx : x ∈ J
    · exact mem_iUnion.mpr ⟨0,hJL hx⟩
    · exact mem_iUnion.mpr ⟨1,hx⟩
  obtain ⟨ρ,hs,hr,-,ht,he,-⟩ := partition E isClosed_univ U ho hc
  have hsub : tsupport (ρ 0) ⊆ L := (ht 0).trans interior_subset
  refine ⟨ρ 0,hs 0,hr 0,hL.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hLO, interior J,isOpen_interior,hKJ,fun x hx => ?_⟩
  have hz : ρ 1 x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx' => (ht 1 hx') (interior_subset hx))
  simpa only [finsum_eq_sum_of_fintype, Fin.sum_univ_two, hz, add_zero] using he x (mem_univ x)

end Curvature.Elliptic.LocalBackground
