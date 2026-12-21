import Curvature.Analysis.Partition

/-!
# Bounded sums of chart localizers

Lemma 19.20 (`st:xb-021:bounded-localizers`). The finite partition
is subordinate to the given domains. Those domains may also be
arbitrary open sets, as in the compact extension argument.
-/

open Set TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel

theorem bounded_localizers {A E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {K : Set M}
    (hK : IsCompact K) (U : A → Set M) (ho : ∀ i, IsOpen (U i))
    (hU : K ⊆ ⋃ i, U i) :
    ∃ (N : ℕ) (j : Fin N → A) (q : Fin N → M → ℝ),
      (K = ∅ → N = 0) ∧ (∀ i, ContMDiff I 𝓘(ℝ) ∞ (q i)) ∧
      (∀ i x, q i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, HasCompactSupport (q i) ∧ tsupport (q i) ⊆ U (j i)) ∧
      (∀ x, ∑ i, q i x ≤ 1) ∧
      (∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, ∑ i, q i x = 1) := by
  obtain ⟨N,j,q,he,hb,hc,hl,hw⟩ := finite_smooth_partition I hK U ho hU
  exact ⟨N,j,fun i => q i,he,fun i => (q i).contMDiff,hb,hc,hl,hw⟩

end Curvature.Bel
