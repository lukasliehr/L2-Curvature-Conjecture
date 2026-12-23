import Curvature.Connection.Classes.LapseSource
import Curvature.Connection.Equations.Lapse

/-!
# The commutator of the wave operator and the leaf Laplacian

Proposition `st:massless-baseline:box-Delta-prop` in a frame algebra. The commutator is
`-T(Cf) - C(Tf) + [a·d,Δ]f` with `Cf = [T,Δ]f`. The evolution of the second form replaces
`T k_ij + d_i a_j` by the electric curvature and products of connection entries, so the spatial
derivatives of the acceleration cancel in front of `d_i d_j f`. All other terms are collected in
`boxRest`.
-/

noncomputable section

namespace Curvature.Connection.FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-! ### The leaf Laplacian of sums and products -/

theorem laplacian_sub (x y : B) : E.lap (x - y) = E.lap x - E.lap y := by
  simp only [E.lap_apply,map_sub,mul_sub,Finset.sum_sub_distrib]
  ring

theorem laplacian_add (x y : B) : E.lap (x + y) = E.lap x + E.lap y := by
  simp only [E.lap_apply,map_add,mul_add,Finset.sum_add_distrib]
  ring

theorem laplacian_neg (x : B) : E.lap (-x) = -E.lap x := by
  simp only [E.lap_apply,map_neg,mul_neg,Finset.sum_neg_distrib]
  ring

theorem laplacian_sum {ι : Type*} (s : Finset ι) (x : ι → B) :
    E.lap (∑ i ∈ s, x i) = ∑ i ∈ s, E.lap (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E.lap_apply]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,laplacian_add,ih]

theorem laplacian_mul (x y : B) :
    E.lap (x * y) = E.lap x * y + x * E.lap y + 2 * ∑ j, E.d j x * E.d j y := by
  have h (j : Fin 3) : E.d j (E.d j (x * y)) - E.β j * E.d j (x * y) =
      (E.d j (E.d j x) - E.β j * E.d j x) * y + x * (E.d j (E.d j y) - E.β j * E.d j y) +
        2 * (E.d j x * E.d j y) := by
    simp only [der_mul,map_add]
    ring
  simp only [E.lap_apply,← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun j _ => h j]
  simp only [Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

/-! ### The commutators with the normal derivative -/

/-- `B_i g = [T,d_i]g = a_i T g + R_i^p d_p g`. -/
def shift (i : Fin 3) (g : B) : B := E.a i * E.T g + ∑ p, E.R i p * E.d p g

/-- `W_p = 2 k_ip a_i - 2 k_ij r_i^p_j`. -/
def commCoeff (p : Fin 3) : B :=
  2 * ∑ i, E.k i p * E.a i - 2 * ∑ i, ∑ j, E.k i j * E.r i p j

/-- `Cg = 2 k_ij d_i d_j g + 2 a_i d_i T g + |k|² T g + W_p d_p g`. -/
def timeComm (g : B) : B := 2 * ∑ i, ∑ j, E.k i j * E.d i (E.d j g) +
  2 * ∑ i, E.a i * E.d i (E.T g) + E.kk * E.T g + ∑ p, E.commCoeff p * E.d p g

theorem T_d (i : Fin 3) (g : B) : E.T (E.d i g) = E.d i (E.T g) + E.shift i g := by
  rw [E.time_space,shift,add_assoc]

theorem T_dd (i j : Fin 3) (g : B) : E.T (E.d i (E.d j g)) =
    E.d i (E.d j (E.T g)) + (E.d i (E.shift j g) + E.shift i (E.d j g)) := by
  rw [E.T_d,E.T_d j,map_add,add_assoc]

variable {E} in
theorem T_laplacian_comm (h : Vacuum E) (g : B) : E.T (E.lap g) = E.lap (E.T g) + E.timeComm g := by
  have ht := T_lap h.momentum h.lap_n g
  have h₁ : ∑ i, ∑ j, E.k i j * ∑ l, E.r i l j * E.d l g =
      ∑ p, (∑ i, ∑ j, E.k i j * E.r i p j) * E.d p g := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
  have h₂ : ∑ i, ∑ j, E.k i j * E.a i * E.d j g = ∑ p, (∑ i, E.k i p * E.a i) * E.d p g := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  simp only [hessLeaf,mul_sub,Finset.sum_sub_distrib,h₁,h₂] at ht
  simp only [timeComm,commCoeff,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  linear_combination ht

/-! ### The remainder -/

/-- The quadratic part of `T k_ij + d_i a_j`. -/
def evolutionRest (i j : Fin 3) : B := -(E.a i * E.a j) + ∑ l, E.r i l j * E.a l +
  ∑ l, (E.k i l + E.q l i) * E.k l j - ∑ l, E.q j l * E.k i l

theorem evolution_word (i j : Fin 3) :
    E.T (E.k i j) + E.d i (E.a j) = E.el j i + E.evolutionRest i j := by
  rw [E.el_formula,evolutionRest]
  ring

/-- The terms of the commutator with two connection entries in front of `d²f` and `dTf` and with a
derivative of an entry or three entries in front of `df` and `Tf`. -/
def boxRest (f : B) : B :=
  -(2 * ∑ i, ∑ j, E.evolutionRest i j * E.d i (E.d j f)) -
    2 * ∑ i, ∑ j, E.k i j * (E.d i (E.shift j f) + E.shift i (E.d j f)) -
    2 * ∑ i, E.a i * ∑ p, E.R i p * E.d p (E.T f) - E.T E.kk * E.T f -
    2 * ∑ p, E.commCoeff p * E.d p (E.T f) - ∑ p, E.T (E.commCoeff p) * E.d p f -
    ∑ p, E.commCoeff p * E.shift p f - ∑ m, E.a m * E.H_S f m - ∑ m, E.lap (E.a m) * E.d m f

/-- The commutator of `a·d` with the leaf Laplacian. -/
theorem acceleration_comm (f : B) : ∑ i, E.a i * E.d i (E.lap f) - E.lap (∑ i, E.a i * E.d i f) =
    -(2 * ∑ i, ∑ j, E.d i (E.a j) * E.d i (E.d j f)) - ∑ m, E.lap (E.a m) * E.d m f -
      ∑ m, E.a m * E.H_S f m := by
  have h (i : Fin 3) : E.lap (E.a i * E.d i f) = E.lap (E.a i) * E.d i f +
      E.a i * E.d i (E.lap f) + E.a i * E.H_S f i +
        2 * ∑ j, E.d j (E.a i) * E.d j (E.d i f) := by
    rw [E.laplacian_mul]
    linear_combination E.a i * E.lap_d f i
  rw [E.laplacian_sum,Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_comm (f := fun i j => E.d i (E.a j) * E.d i (E.d j f))]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  ring

variable {E} in
/-- The commutator of the wave operator and the leaf Laplacian. -/
theorem box_lap (h : Vacuum E) (f : B) : E.box (E.lap f) - E.lap (E.box f) =
    -(4 * ∑ i, ∑ j, E.k i j * E.d i (E.d j (E.T f))) -
      2 * ∑ i, ∑ j, E.el j i * E.d i (E.d j f) - 4 * ∑ i, E.a i * E.d i (E.T (E.T f)) -
      2 * (E.kk + ∑ i, E.a i ^ 2) * E.T (E.T f) - 2 * ∑ i, E.T (E.a i) * E.d i (E.T f) +
      E.boxRest f := by
  have h₁ := T_laplacian_comm h f
  have h₂ := T_laplacian_comm h (E.T f)
  have h₃ : E.T (E.T (E.lap f)) =
      E.lap (E.T (E.T f)) + E.timeComm (E.T f) + E.T (E.timeComm f) := by
    rw [h₁,map_add,h₂]
  have h₄ : E.T (E.timeComm f) =
      2 * ∑ i, ∑ j, E.T (E.k i j) * E.d i (E.d j f) +
        2 * ∑ i, ∑ j, E.k i j * E.d i (E.d j (E.T f)) +
        2 * ∑ i, ∑ j, E.k i j * (E.d i (E.shift j f) + E.shift i (E.d j f)) +
        2 * ∑ i, E.T (E.a i) * E.d i (E.T f) + 2 * ∑ i, E.a i * E.d i (E.T (E.T f)) +
        2 * (∑ i, E.a i ^ 2) * E.T (E.T f) +
        2 * ∑ i, E.a i * ∑ p, E.R i p * E.d p (E.T f) +
        E.T E.kk * E.T f + E.kk * E.T (E.T f) + ∑ p, E.T (E.commCoeff p) * E.d p f +
        ∑ p, E.commCoeff p * E.d p (E.T f) + ∑ p, E.commCoeff p * E.shift p f := by
    have ht (x : B) : E.T (2 * x) = 2 * E.T x := by rw [two_mul,map_add,two_mul]
    simp only [timeComm,map_add,ht,map_sum,der_mul,E.T_dd,E.T_d _ (E.T f),E.T_d _ f,mul_add,
      Finset.sum_add_distrib]
    simp only [shift,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,sq,mul_assoc]
    ring
  have h₅ : ∑ i, ∑ j, E.T (E.k i j) * E.d i (E.d j f) +
      ∑ i, ∑ j, E.d i (E.a j) * E.d i (E.d j f) =
      ∑ i, ∑ j, E.el j i * E.d i (E.d j f) +
        ∑ i, ∑ j, E.evolutionRest i j * E.d i (E.d j f) := by
    simp only [← Finset.sum_add_distrib,← add_mul,E.evolution_word]
  have h₆ := E.acceleration_comm f
  rw [E.box_split,E.box_split,E.laplacian_add,E.laplacian_add,E.laplacian_neg,h₃,h₄,timeComm,
    boxRest]
  linear_combination h₆ - 2 * h₅

end Curvature.Connection.FrameAlgebra
