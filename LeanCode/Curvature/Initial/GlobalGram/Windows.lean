import Curvature.Initial.GlobalGram.Shells

/-!
# Windows of shell differences

For `st:scalar-assembly:global-Gram-thm`, use one counting rule
for adjacent indices, short groups, and the six differences
assigned to each long-range weight. The bounds apply also to
sparse finite sets and empty windows.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalGram

def window (I : Finset ℕ) (a b j : ℕ) := I.filter fun k => k + a ≤ j ∧ j ≤ k + b
def column (I : Finset ℕ) (a b k : ℕ) := I.filter fun j => k + a ≤ j ∧ j ≤ k + b

variable {I : Finset ℕ} {a b j k : ℕ}

theorem mem_window : k ∈ window I a b j ↔ k ∈ I ∧ k + a ≤ j ∧ j ≤ k + b :=
  Finset.mem_filter

theorem window_card (I : Finset ℕ) (a b j : ℕ) :
    (window I a b j).card ≤ b + 1 - a := by
  by_cases h : a ≤ j
  · have hs : window I a b j ⊆ Finset.Icc (j-b) (j-a) := by
      intro k hk
      obtain ⟨_,ha,hb⟩ := mem_window.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    exact (Finset.card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  rw [show window I a b j = ∅ from Finset.eq_empty_iff_forall_notMem.mpr
    (fun k hk => by have := (mem_window.mp hk).2.1; omega),Finset.card_empty]
  exact Nat.zero_le _

theorem column_card (I : Finset ℕ) (a b k : ℕ) :
    (column I a b k).card ≤ b + 1 - a := by
  have hs : column I a b k ⊆ Finset.Icc (k+a) (k+b) := fun j hj =>
    Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
  exact (Finset.card_le_card hs).trans (by rw [Nat.card_Icc]; omega)

theorem swap (I : Finset ℕ) (a b : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ j ∈ I, ∑ k ∈ window I a b j, F j k = ∑ k ∈ I, ∑ j ∈ column I a b k, F j k := by
  simp only [window,column,Finset.sum_filter]
  exact Finset.sum_comm

theorem repeated (I : Finset ℕ) (x : ℕ → ℝ) (s : ℕ → Finset ℕ) (m : ℕ)
    (h : ∀ i, (s i).card ≤ m) :
    ∑ i ∈ I, ∑ _ ∈ s i, x i ^ 2 ≤ (m : ℝ) * ∑ i ∈ I, x i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (sq_nonneg _)

theorem column_squares (I : Finset ℕ) (a b : ℕ) (x : ℕ → ℝ) :
    ∑ j ∈ I, ∑ k ∈ window I a b j, x k ^ 2 ≤
      ((b+1-a : ℕ) : ℝ) * ∑ k ∈ I, x k ^ 2 := by
  rw [swap I a b (fun _ k => x k ^ 2)]
  exact repeated I x _ _ (column_card I a b)

theorem both_squares (I : Finset ℕ) (a b : ℕ) (x : ℕ → ℝ) :
    ∑ j ∈ I, ∑ k ∈ window I a b j, (x j ^ 2 + x k ^ 2) ≤
      2 * ((b+1-a : ℕ) : ℝ) * ∑ k ∈ I, x k ^ 2 := by
  simp only [Finset.sum_add_distrib]
  exact (add_le_add (repeated I x _ _ (window_card I a b)) (column_squares I a b x)).trans_eq
    (by ring)

theorem window_product (I : Finset ℕ) (a b : ℕ) (x : ℕ → ℝ) :
    ∑ j ∈ I, ∑ k ∈ window I a b j, x j * x k ≤
      ((b+1-a : ℕ) : ℝ) * ∑ k ∈ I, x k ^ 2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← mul_assoc]
  refine le_trans ?_ (both_squares I a b x)
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
    nlinarith [sq_nonneg (x j - x k)]

end Curvature.Initial.GlobalGram
