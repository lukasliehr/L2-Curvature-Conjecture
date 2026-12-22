import Curvature.Connection.Equations.OneForms

/-!
# Momentum and the Coulomb condition in a frame algebra

The algebraic content of `repair:connection:S` and of the last statements in
Lemma `st:connection:commutator`. The Ricci entry with a spatial first index
and a temporal second index is minus the momentum. In a vacuum Coulomb frame
the matrix `S` consists of products of two connection entries.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The rotational part of the spatial divergence vanishes. -/
def Coulomb : Prop := ∀ i j : Fin 3, E.S i.succ j.succ = 0

/-- The mixed Ricci entry is minus the momentum. -/
theorem momentum_ricci (j : Fin 3) : ∑ l, E.F l j.succ l 0 = -E.momentum j := by
  have h1 : ∑ l : Fin 3, ∑ m : Fin 3, E.r l m j * E.k m l =
      ∑ l : Fin 3, ∑ m : Fin 3, E.r l m j * E.k l m :=
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [E.k_symm]
  have h2 : ∑ l : Fin 3, E.k l j * E.a l = ∑ l : Fin 3, E.a l * E.k j l :=
    Finset.sum_congr rfl fun l _ => by rw [E.k_symm, mul_comm]
  have h3 : ∑ l : Fin 3, E.d l (E.k j l) = ∑ l : Fin 3, E.d l (E.k l j) :=
    Finset.sum_congr rfl fun l _ => by rw [E.k_symm]
  have h4 : ∑ l : Fin 3, E.β l * E.k j l = ∑ l : Fin 3, E.β l * E.k l j :=
    Finset.sum_congr rfl fun l _ => by rw [E.k_symm]
  rw [E.ricci_formula, E.c_zero, map_zero, sub_zero]
  simp only [Fin.sum_univ_succ (n := 3), E.entry_00, E.entry_k, E.entry_k', E.entry_i0,
    E.entry_r, E.c_zero, E.c_succ, mul_zero, map_zero, add_zero, zero_add, map_neg,
    mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_const_zero, momentum]
  change -(∑ l, E.d l (E.k j l)) + _ - _ = _
  rw [h1, h2, h3, h4]
  ring

theorem Vacuum.momentum {E : FrameAlgebra B} (h : Vacuum E) (j : Fin 3) : E.momentum j = 0 := by
  rw [← neg_eq_zero, ← E.momentum_ricci, h.ricci]

theorem S_apply (u v : Fin 4) : E.S u v = E.div fun i => E.A i.succ u v := E.divM_apply _ u v

theorem S_zero : E.S 0 0 = 0 := by
  simp only [S_apply, div, E.entry_00, map_zero, mul_zero, Finset.sum_const_zero, sub_zero]

theorem S_symm (j : Fin 3) : E.S j.succ 0 = E.S 0 j.succ := by
  simp only [S_apply, div, E.entry_k, E.entry_k']

theorem S_boost (j : Fin 3) :
    E.S 0 j.succ = -E.momentum j - ∑ i, ∑ m, E.r i m j * E.k i m := by
  simp only [S_apply, div, E.entry_k', map_neg, mul_neg, Finset.sum_neg_distrib, momentum]
  ring

/-- The boosts of the spatial divergence are products of connection entries. -/
theorem S_product (hm : ∀ l, E.momentum l = 0) (j : Fin 3) :
    E.S 0 j.succ = ∑ i : Fin 3, ∑ m : Fin 3, E.A i.succ m.succ 0 * E.A i.succ m.succ j.succ := by
  rw [E.S_boost, hm, neg_zero, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [E.entry_k, E.entry_r]; ring

/-- The second-order part of the commutator with a spatial frame derivative. -/
theorem second_part (i : Fin 3) (f : B) :
    ∑ μ, sign μ • ∑ l, E.A μ l i.succ * E.D μ (E.D l f) =
      (∑ l, ∑ m, E.r l m i * E.d l (E.d m f)) - (∑ l, E.k l i * E.d l (E.T f)) -
      (∑ m, E.q m i * E.T (E.d m f)) - E.a i * E.T (E.T f) := by
  simp only [Fin.sum_univ_succ (n := 3), sign_zero, sign_succ, one_smul, neg_smul, E.entry_0i,
    E.entry_k', E.entry_r, E.entry_ij, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  change -(E.a i * E.T (E.T f) + ∑ m, E.q m i * E.T (E.d m f)) +
    (-(∑ l, E.k l i * E.d l (E.T f)) + ∑ l, ∑ m, E.r l m i * E.d l (E.d m f)) = _
  ring

end Curvature.Connection.FrameAlgebra
