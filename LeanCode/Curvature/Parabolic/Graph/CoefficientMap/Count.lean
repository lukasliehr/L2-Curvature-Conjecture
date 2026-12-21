import Curvature.Parabolic.Coefficients.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Counting the mixed derivatives for the coefficient estimate

Use time, two spatial coordinates and the three jet coordinates.
Each multi-index occurs once even though two of the coordinates
lift to the same ambient vertical direction.
-/

open Finset
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient
open Sobolev (MultiIndex indices mem_indices)

abbrev Orders := Σ _ : ℕ, Σ _ : MultiIndex 2, MultiIndex 3
abbrev Letters := Option (Fin 2 ⊕ Fin 3)

def orders (n : ℕ) : Finset Orders :=
  (range (n+1)).sigma fun k => (indices 2 (n-k)).sigma fun u =>
    indices 3 (n-k-∑ i, u i)

def order (w : Orders) := w.1 + ((∑ i, w.2.1 i) + ∑ j, w.2.2 j)

theorem axes_length (k : ℕ) (u : MultiIndex 2) (v : MultiIndex 3) :
    (Coefficients.axes k u v).length = order ⟨k,u,v⟩ := by
  simp only [Coefficients.axes,List.length_append,List.length_replicate,
    List.length_map,Composition.axes_length,order]

theorem mem_orders {n : ℕ} {w : Orders} : w ∈ orders n ↔ order w ≤ n := by
  simp only [orders,mem_sigma,mem_range,mem_indices,order]
  omega

private def collect : Orders ≃ (Letters → ℕ) where
  toFun w i := i.elim w.1 (Sum.elim w.2.1 w.2.2)
  invFun v := ⟨v none,fun i => v (some (.inl i)),fun j => v (some (.inr j))⟩
  left_inv := fun _ => rfl
  right_inv := by
    intro v
    funext i
    rcases i with _|⟨i|j⟩ <;> rfl

private theorem sum_collect (w : Orders) : ∑ i, collect w i = order w := by
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  rfl

theorem order_card {m n : ℕ} (hm : m ≤ n) :
    #{w ∈ orders n | order w = m} = Nat.choose (m+5) 5 := by
  have hc := card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset Letters)) m
  rw [finsuppAntidiag,card_map,card_attach,card_univ] at hc
  have he : Fintype.card Letters = 6 := by simp [Letters]
  rw [he,show 6+m-1 = m+5 by omega,Nat.choose_symm_add] at hc
  refine Eq.trans (card_equiv collect ?_) hc
  intro w
  simp only [mem_filter,mem_orders,mem_piAntidiag,sum_collect,mem_univ,
    implies_true,and_true]
  exact ⟨And.right,fun hw => ⟨hw.trans_le hm,hw⟩⟩

theorem sum_orders (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ range (n+1), ∑ u ∈ indices 2 (n-k), ∑ v ∈ indices 3 (n-k-∑ i, u i),
      f (Coefficients.axes k u v).length) =
      ∑ m ∈ range (n+1), (Nat.choose (m+5) 5 : ℝ) * f m := by
  have hm : ∀ w ∈ orders n, order w ∈ range (n+1) :=
    fun _ hw => mem_range.mpr (Nat.lt_succ_of_le (mem_orders.mp hw))
  calc
    _ = ∑ w ∈ orders n, f (order w) := by
      simp only [orders,sum_sigma,axes_length]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to' hm f]
      refine sum_congr rfl fun m h => ?_
      rw [← order_card (Nat.le_of_lt_succ (mem_range.mp h)),sum_const,nsmul_eq_mul]

end Curvature.Parabolic.Graph.Coefficient
