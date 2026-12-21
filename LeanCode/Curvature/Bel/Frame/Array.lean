import Curvature.Algebra.Blocks

/-!
# Spatial symbol and the four-dimensional volume table

Lemma 19.4 (`st:bel:frame`). The three-index sign is the one used
in the Cartan calculation. The volume has identity off-diagonal
blocks and zero diagonal blocks on the six representative pairs.
-/

noncomputable section

namespace Curvature.WeylArray

theorem epsilon_cyclic (i j k : Spatial) : epsilon i j k = epsilon j k i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem epsilon_swap (i j k : Spatial) : epsilon i j k = -epsilon j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | rfl | exact (neg_zero : -(0 : ℝ) = 0).symm | exact (neg_neg _).symm

theorem epsilon_reverse (i j k : Spatial) : epsilon i j k = -epsilon k j i := by
  rw [epsilon_cyclic,epsilon_swap j k]

theorem epsilon_bar (i j : Spatial) : epsilon (barL i) (barR i) j = delta i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem epsilon_contract (i j l m : Spatial) :
    (∑ k, epsilon i k l * epsilon j k m) = delta i j * delta l m - delta i m * delta l j := by
  let f (i l j m : Spatial) := (∑ k, epsilon i k l * epsilon j k m) -
    (delta i j * delta l m - delta i m * delta l j)
  have h₁ (i l j m : Spatial) : f i l j m = -f l i j m := by
    unfold f
    simp only [epsilon_reverse i _ l, neg_mul, Finset.sum_neg_distrib]
    ring
  have h₂ (i l j m : Spatial) : f i l j m = -f i l m j := by
    unfold f
    simp only [epsilon_reverse j _ m, mul_neg, Finset.sum_neg_distrib]
    ring
  apply sub_eq_zero.mp
  refine spatial_pair_zero (fun a b => f a b j m) (fun a b => h₁ a b j m) ?_ i l
  intro a
  refine spatial_pair_zero _ (h₂ (barL a) (barR a)) ?_ j m
  intro c
  fin_cases a <;> fin_cases c <;>
    simp +decide [f,Fin.sum_univ_three,epsilon,delta,barL,barR]

theorem epsilon_contract_two (i j : Spatial) :
    (∑ k, ∑ l, epsilon i k l * epsilon j k l) = 2 * delta i j := by
  rw [Finset.sum_comm]
  simp only [epsilon_contract]
  simp [delta,Finset.sum_sub_distrib]
  split <;> norm_num

/-- Spatial pairs of any alternating array are determined by the
three ordered representatives. -/
theorem spatial_pair (f : Slot → Slot → ℝ) (h : ∀ a b, f a b = -f b a)
    (i j : Spatial) : f i.succ j.succ = ∑ m, epsilon i j m * f (left m) (right m) := by
  apply sub_eq_zero.mp
  refine spatial_pair_zero
    (fun p q => f p.succ q.succ - ∑ m, epsilon p q m * f (left m) (right m)) ?_ ?_ i j
  · intro p q
    simp only [epsilon_swap p q,neg_mul,Finset.sum_neg_distrib]
    rw [h p.succ q.succ]
    ring
  · intro k
    simp [epsilon_bar,delta,ite_mul,left,right]

def epsilon4 : Components := W 0 1

theorem epsilon4_skew : PairSkew epsilon4 := W_skew _ _

@[simp] theorem epsilon4_tt (i j : Spatial) : epsilon4 0 i.succ 0 j.succ = 0 := W_tt _ _ _ _
@[simp] theorem epsilon4_ts (i j : Spatial) :
    epsilon4 0 i.succ (left j) (right j) = delta i j := by
  rw [epsilon4,W_ts,Matrix.one_apply]; rfl

@[simp] theorem epsilon4_st (i j : Spatial) :
    epsilon4 (left i) (right i) 0 j.succ = delta i j := by
  rw [epsilon4,W_st,Matrix.one_apply]; rfl

@[simp] theorem epsilon4_ss (i j : Spatial) :
    epsilon4 (left i) (right i) (left j) (right j) = 0 := by
  simp [epsilon4]

theorem epsilon4_time (i j k : Spatial) :
    epsilon4 0 i.succ j.succ k.succ = epsilon i j k := by
  rw [spatial_pair _ (epsilon4_skew.second 0 i.succ)]
  simp [delta,mul_ite,← epsilon_cyclic i j k]

theorem epsilon4_space_time (i j k : Spatial) :
    epsilon4 i.succ j.succ 0 k.succ = epsilon i j k := by
  rw [spatial_pair (fun a b => epsilon4 a b 0 k.succ) (fun a b => epsilon4_skew.first a b _ _)]
  simp [delta,mul_ite]

theorem epsilon4_time_last (i j k : Spatial) :
    epsilon4 i.succ j.succ k.succ 0 = -epsilon i j k := by
  rw [epsilon4_skew.second,epsilon4_space_time]

theorem epsilon4_space (i j k l : Spatial) :
    epsilon4 i.succ j.succ k.succ l.succ = 0 := by
  rw [spatial_pair (fun a b => epsilon4 a b k.succ l.succ)
    (fun a b => epsilon4_skew.first a b _ _)]
  simp_rw [spatial_pair _ (epsilon4_skew.second (left _) (right _)) k l]
  simp

/-- Raising all indices multiplies the volume by the signature sign. -/
theorem epsilon4_raise_all (a b c d : Slot) :
    sign a * sign b * sign c * sign d * epsilon4 a b c d = -epsilon4 a b c d := by
  have short (a b c d : Slot) (h : a = b ∨ c = d) :
      sign a * sign b * sign c * sign d * epsilon4 a b c d = -epsilon4 a b c d := by
    rcases h with rfl | rfl <;> simp [epsilon4_skew.first_diag,epsilon4_skew.second_diag]
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    cases c using Fin.cases <;> cases d using Fin.cases <;>
    first | apply short; exact Or.inl rfl | apply short; exact Or.inr rfl |
      simp [epsilon4_space,epsilon4_skew.first _ 0,
        epsilon4_skew.second _ _ _ 0]

theorem epsilon4_raise_two (i j k l : Spatial) :
    sign j.succ * sign k.succ * epsilon4 0 i.succ j.succ k.succ = epsilon i j k ∧
    sign 0 * sign k.succ * epsilon4 i.succ j.succ 0 k.succ = -epsilon i j k ∧
    sign 0 * sign k.succ * epsilon4 0 i.succ 0 k.succ = 0 ∧
    sign k.succ * sign l.succ * epsilon4 i.succ j.succ k.succ l.succ = 0 := by
  simp [epsilon4_time,epsilon4_space_time,epsilon4_space]

end Curvature.WeylArray
