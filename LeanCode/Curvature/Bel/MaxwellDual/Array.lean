import Curvature.Bel.Reconstruction.Dual

/-!
# Polarized Maxwell identity in an oriented frame

Lemma 19.8 (`st:bel:maxwell-dual`). The two alternating forms are
independent. Passing to the ordered pairs exhibits the exact signs
of the dual and the factor of two in the full contraction.
-/

noncomputable section

namespace Curvature.Bel.Maxwell
open WeylArray

abbrev Form := Matrix Slot Slot ℝ

def Skew (F : Form) : Prop := ∀ i j, F i j = -F j i

def dual (F : Form) : Form := Matrix.of fun a b =>
  (1/2 : ℝ) * ∑ i, ∑ j, sign i * sign j * epsilon4 a b i j * F i j

def row (F G : Form) (a b : Slot) : ℝ := ∑ i, sign i * (F a i * G b i)

def full (F G : Form) : ℝ := ∑ i, sign i * row F G i i

variable {F G : Form}

theorem Skew.diag (h : Skew F) (i : Slot) : F i i = 0 := by
  linarith only [h i i]

theorem Skew.ext (h : Skew F) (k : Skew G)
    (ht : ∀ i : Spatial, F 0 i.succ = G 0 i.succ)
    (hs : ∀ i, F (left i) (right i) = G (left i) (right i)) : F = G := by
  ext i j
  apply sub_eq_zero.mp
  refine pair_zero (fun a b => F a b - G a b) ?_ (fun a => sub_eq_zero.mpr (ht a))
    (fun a => sub_eq_zero.mpr (hs a)) i j
  intro a b
  rw [h a b,k a b]
  ring

theorem Skew.table (h : Skew F) :
    F = skewPair (fun i => F 0 i.succ) (fun i => F (left i) (right i)) :=
  h.ext (skewPair_swap _ _) (by intro i; simp) (by intro i; simp)

theorem dual_skew (F : Form) : Skew (dual F) := by
  intro i j
  simp only [dual,Matrix.of_apply,epsilon4_skew.first i j,mul_neg,neg_mul,
    Finset.sum_neg_distrib]

theorem dual_pairs (h : Skew F) (a b : Slot) :
    dual F a b = ∑ i : Spatial, (-epsilon4 0 i.succ a b * F 0 i.succ +
      epsilon4 (left i) (right i) a b * F (left i) (right i)) := by
  rw [dual,Matrix.of_apply,sum_pairs]
  · simp only [epsilon4_symm.exchange a b,left,right,sign_succ,sign_zero,mul_one,one_mul,
      neg_mul]
    ring
  · intro p q
    rw [epsilon4_skew.second a b p q,h p q]
    ring
  · intro p; rw [h.diag,mul_zero]

theorem dual_table (f g : Spatial → ℝ) :
    dual (skewPair f g) = skewPair g (fun i => -f i) := by
  refine (dual_skew _).ext (skewPair_swap _ _) ?_ ?_ <;> intro i <;>
    rw [dual_pairs (skewPair_swap f g)] <;> simp [delta,neg_mul,ite_mul]

theorem full_table (f g p q : Spatial → ℝ) :
    full (skewPair f g) (skewPair p q) = 2 * ∑ i, (-(f i * p i) + g i * q i) := by
  conv_lhs => simp only [full,row,Finset.mul_sum]
  rw [sum_pairs]
  · simp only [skewPair_space,skewPair_time]
    simp [left,right]
  · intro a b
    rw [skewPair_swap f g a b,skewPair_swap p q a b]
    ring
  · intro a
    have hh : Skew (skewPair f g) := skewPair_swap _ _
    simp [hh.diag]

private theorem table_identity (f g p q : Spatial → ℝ) (a b : Slot) :
    row (dual (skewPair f g)) (dual (skewPair p q)) a b =
      row (skewPair p q) (skewPair f g) a b -
        1/2 * lorentz a b * full (skewPair f g) (skewPair p q) := by
  rw [dual_table,dual_table,full_table]
  fin_cases a <;> fin_cases b <;>
    simp +decide [row,Fin.sum_univ_four,Fin.sum_univ_three,sign,skewPair,lorentz] <;> ring

theorem dual_identity (h : Skew F) (k : Skew G) (a b : Slot) :
    row (dual F) (dual G) a b = row G F a b - 1/2 * lorentz a b * full F G := by
  rw [h.table,k.table]
  exact table_identity _ _ _ _ _ _

theorem row_swap (F G : Form) (a b : Slot) : row G F b a = row F G a b :=
  Finset.sum_congr rfl fun _ _ => by rw [mul_comm (G _ _)]

theorem full_swap (F G : Form) : full G F = full F G :=
  Finset.sum_congr rfl fun _ _ => by rw [row_swap G F]

end Curvature.Bel.Maxwell
