import Curvature.Recovery.Datum.FrameCommutator
import Curvature.Recovery.ForcingClasses.CurlSource
import Curvature.Recovery.ForcingClasses.LeafCommutator

/-!
# Classes of the differentiated forcing

Lemma `st:all-forcing:classes-lemma`. The entries of `d d_{I₁} [□,d_i] d_{I₂} B`, of
`d^(m-1) □ curl A` and of `d^(m-1) [□,Δ]B` are bounded lists over the generators (Q) and (T) of the
order `m`. The common length and the common bound of the coefficients are the maxima of the numbers
in the lemmas on the frame commutator, the curl and the leaf commutator, so they depend on `m` only.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery.ForcingClasses

open Connection (Mat Setting matrix operatorComm)
open Generators
open LapseWords (dW)

universe u v w

/-- **Lemma** `st:all-forcing:classes-lemma`. For every `m` there are a length `N` and a bound `b`
with the following property for all data of `st:fd178-1:generators`. The entries of the arrays
`d_l d_{I₁} [□,d_i] d_{I₂} B` for `|I₁| + 1 + |I₂| = m` belong to `𝓛_{N,b}((Q) ∪ (T))`, and so do
the entries of `d_W □ curl A` and of `d_W [□,Δ]B` for `|W| = m-1`. The curl is the ordered one,
`(curl A)_i = ∑ ε_ijl d_j A_l` with `ε_123 = 1`. For `m = 0` there are no such words. -/
theorem forcing_classes (m : ℕ) : ∃ (N : ℕ) (b : ℝ), 0 ≤ b ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t) (B : Fin 3 → M → Mat), GeneratorData C B →
        (∀ (i l : Fin 3) (I₁ I₂ : List (Fin 3)), I₁.length + 1 + I₂.length = m →
          ∀ (j : Fin 3) (α β : Fin 4), (fun p => C.d (dW C I₁ (operatorComm C.box
            (fun h q => C.d h q i) (dW C I₂ fun q => B j q α β))) p l) ∈
              lists (contractions C B m ∪ productTerms C B m) N b) ∧
        (∀ W : List (Fin 3), W.length + 1 = m → ∀ (i : Fin 3) (α β : Fin 4),
          dW C W (fun p => matrix C.box (C.signedCurl i) p α β) ∈
            lists (contractions C B m ∪ productTerms C B m) N b) ∧
        ∀ W : List (Fin 3), W.length + 1 = m → ∀ (j : Fin 3) (α β : Fin 4),
          dW C W (operatorComm C.box C.lap fun q => B j q α β) ∈
            lists (contractions C B m ∪ productTerms C B m) N b := by
  obtain ⟨N,b,hb,h⟩ := leaf_commutator_word.{u,v,w}
  refine ⟨max (frameCount m) (max (curlTerms * generatorCount m) (N * generatorCount m)),max 4 b,
    le_max_of_le_right hb,fun C B d => ⟨fun i l I₁ I₂ hI j α β => ?_,fun W hW i α β => ?_,
      fun W hW j α β => ?_⟩⟩
  · exact lists_mono subset_rfl (le_max_left _ _) (le_max_of_le_left (by norm_num))
      (frame_commutator d i l I₁ I₂ (by omega) ⟨j,α,β,rfl⟩).2
  · exact lists_mono subset_rfl (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _)
      (signed_curl_word d W hW i α β)
  · exact lists_mono subset_rfl (le_max_of_le_right (le_max_right _ _)) (le_max_right _ _)
      (h C B d m W hW _ ⟨j,α,β,rfl⟩)

end Curvature.Recovery.ForcingClasses
