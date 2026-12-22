import Curvature.Analysis.Partition
import Curvature.Sobolev.WeakDerivative

/-!
# A compact smooth test equal to one near a compact set

Lemma `st:fm038-1:compact-cutoff`. The open neighbourhood and the
support of the test both lie in the prescribed open set.
-/

open Set TopologicalSpace
open scoped Distributions

namespace Curvature.Elliptic.ScalarChart

theorem compact_cutoff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Opens V} {K : Set V} (hK : IsCompact K) (h : K ⊆ U) :
    ∃ ζ : 𝓓(U, ℝ), (∀ x, ζ x ∈ Icc 0 1) ∧
      ∃ W : Set V, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ ∀ x ∈ W, ζ x = 1 := by
  obtain ⟨f,hf,hb,hc,hs,⟨W,hw,hkw,ho⟩,_⟩ := euclidean_cutoff hK U.isOpen h
  exact ⟨⟨f,hf,hc,hs⟩,hb,W ∩ U,hw.inter U.isOpen,subset_inter hkw h,inter_subset_right,
    fun x hx => ho x hx.1⟩

end Curvature.Elliptic.ScalarChart
