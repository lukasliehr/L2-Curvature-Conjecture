import Mathlib.Data.Set.Countable
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WellFounded

/-!
# Countably many nested subsequence choices

`st:fm019-2:diagonal`. The tail starting with the k-th diagonal element
is a subsequence of the stage that settled the k-th property.
-/

open Set Function
namespace Curvature.Harmonic

theorem diagonal {E : Type*} [Countable E] (P : E → (ℕ → ℕ) → Prop)
    (extract : ∀ e i, StrictMono i → ∃ k : ℕ → ℕ, StrictMono k ∧ P e (i ∘ k))
    (subseq : ∀ e i, StrictMono i → P e i → ∀ k : ℕ → ℕ, StrictMono k → P e (i ∘ k))
    (tail : ∀ e i, StrictMono i → ∀ n : ℕ, P e (fun j => i (n + j)) → P e i) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ e, P e i := by
  classical
  cases isEmpty_or_nonempty E with
  | inl h => exact ⟨id,strictMono_id,fun e => (h.false e).elim⟩
  | inr h =>
    obtain ⟨e,he⟩ := exists_surjective_nat E
    let Index := {i : ℕ → ℕ // StrictMono i}
    have hex (n : ℕ) (i : Index) : ∃ k : Index, P (e n) (i.val ∘ k.val) := by
      obtain ⟨k,hk,hp⟩ := extract (e n) i.val i.property
      exact ⟨⟨k,hk⟩,hp⟩
    choose k hk using hex
    let rows : ℕ → Index := Nat.rec ⟨id,strictMono_id⟩
      (fun n i => ⟨i.val ∘ (k n i).val, i.property.comp (k n i).property⟩)
    have step (n) : (rows (n+1)).val = (rows n).val ∘ (k n (rows n)).val := rfl
    have nested : Antitone (fun n => range (rows n).val) := by
      apply antitone_nat_of_succ_le
      intro n
      rw [step n]
      exact range_comp_subset_range _ _
    let i := fun n => (rows (n+1)).val n
    have hi : StrictMono i := by
      apply strictMono_nat_of_lt_succ
      intro n
      change (rows (n+1)).val n < (rows (n+2)).val (n+1)
      rw [step (n+1), comp_apply]
      exact (rows (n+1)).property (lt_of_lt_of_le (Nat.lt_succ_self _)
        (k (n+1) (rows (n+1))).property.le_apply)
    refine ⟨i,hi,fun a => ?_⟩
    obtain ⟨n,rfl⟩ := he a
    have hh (j : ℕ) : ∃ m, (rows (n+1)).val m = i (n+j) :=
      nested (show n+1 ≤ n+j+1 by omega) (mem_range_self (n+j))
    choose l hl using hh
    have hmono : StrictMono l := by
      intro j j' hj
      exact (rows (n+1)).property.lt_iff_lt.mp (by rw [hl,hl]; exact hi (by omega))
    apply tail (e n) i hi n
    rw [show (fun j => i (n+j)) = (rows (n+1)).val ∘ l from funext fun j => (hl j).symm]
    exact subseq (e n) _ (rows (n+1)).property (hk n (rows n)) l hmono

end Curvature.Harmonic
