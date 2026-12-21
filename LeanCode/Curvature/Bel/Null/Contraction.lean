import Curvature.Bel.Null.Table

/-!
# Ordered square sum after contraction with the null direction

For each first pair sum the four possible remaining slots. Complementary
first pairs give the same contribution. Reversing either representative
accounts for a second factor of two.
-/

open Module
noncomputable section

namespace Curvature.Bel.Null

open WeylArray

def contractedSq (U : Components) : ℝ :=
  ∑ i, ∑ j, ∑ k, (U i j k 0 + U i j k 3) ^ 2

def rowSq (a d : Spatial → ℝ) : ℝ :=
  2 * a 2 ^ 2 + (a 0 + d 1) ^ 2 + (a 1 - d 0) ^ 2

theorem skew_row (a d : Spatial → ℝ) :
    (∑ k, (skewPair a d k 0 + skewPair a d k 3) ^ 2) = rowSq a d := by
  rw [Fin.sum_univ_four]
  change (0 + a 2) ^ 2 + (-a 0 + -d 1) ^ 2 + (-a 1 + d 0) ^ 2 + (-a 2 + 0) ^ 2 = _
  unfold rowSq
  ring

theorem two_rows (a d : Spatial → ℝ) :
    rowSq a d + rowSq d (-a) = 2 * ((∑ i, a i ^ 2) + (∑ i, d i ^ 2) +
      2 * (a 0 * d 1 - a 1 * d 0)) := by
  simp only [rowSq,Fin.sum_univ_three,Pi.neg_apply]
  ring

theorem contracted_table {A D : Block} (ha : A.IsSymm) (hd : D.IsSymm) :
    contractedSq (W A D) = 4 * (energy A D + flux A D 2) := by
  let f (i j : Slot) := ∑ k, (W A D i j k 0 + W A D i j k 3) ^ 2
  have ht (i : Spatial) : f 0 i.succ = rowSq (A i) (D i) := by
    simp only [f,W,skewPair_time,skew_row]
  have hs (i : Spatial) : f (left i) (right i) = rowSq (D i) (-A i) := by
    simp only [f,W,skewPair_space]
    exact skew_row _ _
  have hx (i j : Slot) : f i j = f j i := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(W_skew A D).first i j k 0,(W_skew A D).first i j k 3,← neg_add,neg_sq]
  have hz (i : Slot) : f i i = 0 := by simp [f,(W_skew A D).first_diag]
  change (∑ i, ∑ j, f i j) = _
  rw [sum_pairs f hx hz,flux_three]
  simp only [ht,hs,two_rows,Finset.sum_add_distrib,← Finset.mul_sum,
    ha.apply 0,ha.apply 1,hd.apply 0,hd.apply 1,energy,blockLengthSq]
  ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem contracted_eq (b : Basis Slot ℝ V) (F : Tensor V 0 4) :
    (∑ i, ∑ j, ∑ k, Tensor.components b 0 3 (insertLast F (outgoing b))
      (Fin.elim0,![i,j,k]) ^ 2) = contractedSq (entries b F) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply]
  have hx : (b ∘ ![i,j,k]) = ![b i,b j,b k] := by
    funext a; fin_cases a <;> rfl
  rw [hx,insertLast_apply,outgoing,value_add3,entries_apply,entries_apply]

end Curvature.Bel.Null
