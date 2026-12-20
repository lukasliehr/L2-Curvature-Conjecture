import Curvature.Weighted.Ordered
import Mathlib.Data.List.Permutation

/-!
# Multiplicities of ordered coordinate derivatives

Definition 42.1, `st:classical-extension:notation`. Every multi-index
occurs at least once. Its ordered strings inject into the permutations
of a canonical list, giving the required factorial bound over every order.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

abbrev Word (m : ℕ) := Σ j : Fin (m + 1), StringIndex j.val

variable {m : ℕ}

def toIndex (σ : Word m) : JetIndex m :=
  ⟨multiplicity σ.2, mem_indices.mpr
    ((degree_multiplicity σ.2).trans_le (Nat.le_of_lt_succ σ.1.isLt))⟩

@[simp] theorem degree_toIndex (σ : Word m) : degree (toIndex σ).val = σ.1.val :=
  degree_multiplicity σ.2

private def wordList (σ : Word m) := List.ofFn σ.2

private theorem wordList_injective : Function.Injective (wordList (m := m)) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ he
  have hij := congrArg List.length he
  simp only [wordList, List.length_ofFn] at hij
  have h : i = j := Fin.ext hij
  subst j
  exact congrArg (Sigma.mk i) (List.ofFn_injective he)

private def canonical (α : Weighted.Index) : List (Fin 3) :=
  (List.finRange 3).flatMap fun i => List.replicate (α i) i

private theorem count_canonical (α : Weighted.Index) (i : Fin 3) :
    (canonical α).count i = α i := by
  rw [canonical, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange _)]
  simp [List.count_replicate]

private theorem length_canonical (α : Weighted.Index) : (canonical α).length = degree α := by
  simp only [canonical, List.length_flatMap, List.length_replicate]
  exact (List.sum_toFinset α (List.nodup_finRange 3)).symm.trans (by simp [degree])

/-- The sorted word is a section of the multiplicity map. -/
def sortedWord (α : JetIndex m) : Word m :=
  ⟨⟨(canonical α.val).length, Nat.lt_succ_of_le
    ((length_canonical α.val).trans_le (mem_indices.mp α.property))⟩, (canonical α.val).get⟩

@[simp] theorem toIndex_sortedWord (α : JetIndex m) : toIndex (sortedWord α) = α := by
  apply Subtype.ext
  funext i
  simp [toIndex, sortedWord, Weighted.multiplicity, List.ofFn_get, count_canonical]

def wordCount (α : JetIndex m) : ℕ := (Finset.univ.filter fun σ : Word m => toIndex σ = α).card

theorem wordCount_pos (α : JetIndex m) : 0 < wordCount α :=
  Finset.card_pos.mpr ⟨sortedWord α, by simp⟩

theorem wordCount_le (α : JetIndex m) : wordCount α ≤ m.factorial := by
  let l := canonical α.val
  refine le_trans (b := l.permutations.toFinset.card)
    (Finset.card_le_card_of_injOn wordList ?_ wordList_injective.injOn)
    (l.permutations.toFinset_card_le.trans ?_)
  · intro σ hσ
    obtain ⟨_, he⟩ := Finset.mem_filter.mp hσ
    apply List.mem_toFinset.mpr
    apply List.mem_permutations.mpr
    refine List.perm_iff_count.mpr fun i => ?_
    change (toIndex σ).val i = (canonical α.val).count i
    rw [he, count_canonical]
  · rw [List.length_permutations, length_canonical]
    exact Nat.factorial_le (mem_indices.mp α.property)

theorem sum_words (u : JetIndex m → ℝ≥0∞) :
    ∑ σ : Word m, u (toIndex σ) = ∑ α, (wordCount α : ℝ≥0∞) * u α := by
  rw [← Finset.sum_fiberwise Finset.univ toIndex]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold wordCount
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun σ hσ => congrArg u (Finset.mem_filter.mp hσ).2

theorem sum_word_bounds (u : JetIndex m → ℝ≥0∞) :
    ∑ α, u α ≤ ∑ σ : Word m, u (toIndex σ) ∧
    ∑ σ : Word m, u (toIndex σ) ≤ m.factorial * ∑ α, u α := by
  rw [sum_words, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun α _ => le_mul_of_one_le_left' (by exact_mod_cast wordCount_pos α)
  · exact Finset.sum_le_sum fun α _ => mul_le_mul_left (by exact_mod_cast wordCount_le α) _

end Curvature.Extension.Classical
