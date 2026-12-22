import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The algebra of an adapted orthonormal frame

The connection equations of Section 37 are identities in a commutative real
algebra with four derivations and four matrices. This file records the
relations satisfied by the frame of a maximal foliation, namely skewness of
the connection, symmetry and vanishing trace of the second fundamental form,
the logarithmic gradient of the lapse, the frame brackets and the symmetry of
the Ricci trace. Every relation is an equation. Hence a product of such
algebras is again one, which later gives formulas uniform in the foliation.
-/

open Matrix
noncomputable section

namespace Curvature.Connection

section Entrywise

variable {B : Type*} [CommRing B] [Algebra ℝ B] {l m n : Type*}
    (δ : Derivation ℝ B B)

theorem der_mul (x y : B) : δ (x * y) = δ x * y + x * δ y := by
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm y]

/-- A derivation acting on every matrix entry. -/
def matD : Matrix m n B →ₗ[ℝ] Matrix m n B := (δ : B →ₗ[ℝ] B).mapMatrix

theorem matD_apply (U : Matrix m n B) (i : m) (j : n) : matD δ U i j = δ (U i j) := rfl

theorem matD_smul (b : B) (U : Matrix m n B) :
    matD δ (b • U) = δ b • U + b • matD δ U := by
  ext i j
  simp only [matD_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, δ.leibniz]
  ring

theorem matD_mul [Fintype m] (U : Matrix l m B) (V : Matrix m n B) :
    matD δ (U * V) = matD δ U * V + U * matD δ V := by
  ext i j
  simp only [matD_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, δ.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem matD_lie [Fintype n] (U V : Matrix n n B) :
    matD δ ⁅U, V⁆ = ⁅matD δ U, V⁆ + ⁅U, matD δ V⁆ := by
  simp only [Ring.lie_def, map_sub, matD_mul]
  abel

omit [Algebra ℝ B] in
theorem lie_swap [Fintype n] (U V : Matrix n n B) : ⁅U, V⁆ = -⁅V, U⁆ := by
  rw [Ring.lie_def, Ring.lie_def, neg_sub]

end Entrywise

/-- Cartan's expression with the frame bracket written through the connection. -/
def cartanForm {B : Type*} [CommRing B] [Algebra ℝ B] (D : Fin 4 → Derivation ℝ B B)
    (A : Fin 4 → Matrix (Fin 4) (Fin 4) B) (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) B :=
  matD (D μ) (A ν) - matD (D ν) (A μ) - ∑ l, (A μ l ν - A ν l μ) • A l + ⁅A μ, A ν⁆

/-- The relations of an adapted orthonormal frame on a maximal foliation. -/
structure FrameAlgebra (B : Type*) [CommRing B] [Algebra ℝ B] where
  D : Fin 4 → Derivation ℝ B B
  A : Fin 4 → Matrix (Fin 4) (Fin 4) B
  n : Bˣ
  diag (μ : Fin 4) : A μ 0 0 = 0
  rot (μ : Fin 4) (i j : Fin 3) : A μ i.succ j.succ = -A μ j.succ i.succ
  boost (μ : Fin 4) (i : Fin 3) : A μ 0 i.succ = A μ i.succ 0
  symm (i j : Fin 3) : A i.succ j.succ 0 = A j.succ i.succ 0
  maximal : ∑ i : Fin 3, A i.succ i.succ 0 = 0
  lapse (i : Fin 3) : D i.succ n = n * A 0 i.succ 0
  bracket (μ ν : Fin 4) (f : B) :
    D μ (D ν f) - D ν (D μ f) = ∑ l, (A μ l ν - A ν l μ) * D l f
  ricci (μ ν : Fin 4) : ∑ l, cartanForm D A l μ l ν = ∑ l, cartanForm D A l ν l μ

namespace FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- Unit normal derivative. -/
def T : Derivation ℝ B B := E.D 0
/-- Spatial frame derivatives. -/
def d (i : Fin 3) : Derivation ℝ B B := E.D i.succ
/-- Acceleration. -/
def a (i : Fin 3) : B := E.A 0 i.succ 0
/-- Second fundamental form. -/
def k (i j : Fin 3) : B := -E.A i.succ j.succ 0
/-- Rotational spatial connection, direction, upper and lower index. -/
def r (i l j : Fin 3) : B := E.A i.succ l.succ j.succ
/-- Rotational temporal connection, upper and lower index. -/
def q (l j : Fin 3) : B := E.A 0 l.succ j.succ
/-- Spatial coefficient of the bracket of the normal and a spatial direction. -/
def R (i l : Fin 3) : B := E.k i l + E.q l i
def β (l : Fin 3) : B := ∑ i, E.r i l i
def F (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) B := cartanForm E.D E.A μ ν

/-- Trace of the connection over direction and upper index. -/
def c (l : Fin 4) : B := ∑ μ, E.A μ μ l

theorem k_symm (i j : Fin 3) : E.k i j = E.k j i := congrArg Neg.neg (E.symm i j)
theorem r_skew (i l j : Fin 3) : E.r i l j = -E.r i j l := E.rot i.succ l j
theorem q_skew (l j : Fin 3) : E.q l j = -E.q j l := E.rot 0 l j
theorem k_trace : ∑ i, E.k i i = 0 := by
  simp only [k, Finset.sum_neg_distrib, E.maximal, neg_zero]

theorem skew_zero {x : B} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel x
  simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul, smul_zero] using
    congrArg ((2 : ℝ)⁻¹ • ·) h2

theorem r_diag (i l : Fin 3) : E.r i l l = 0 := skew_zero (E.r_skew i l l)
theorem q_diag (l : Fin 3) : E.q l l = 0 := skew_zero (E.q_skew l l)

theorem entry_00 (μ : Fin 4) : E.A μ 0 0 = 0 := E.diag μ
theorem entry_i0 (i : Fin 3) : E.A 0 i.succ 0 = E.a i := rfl
theorem entry_0i (i : Fin 3) : E.A 0 0 i.succ = E.a i := E.boost 0 i
theorem entry_ij (i j : Fin 3) : E.A 0 i.succ j.succ = E.q i j := rfl
theorem entry_k (i j : Fin 3) : E.A i.succ j.succ 0 = -E.k i j := (neg_neg _).symm
theorem entry_k' (i j : Fin 3) : E.A i.succ 0 j.succ = -E.k i j :=
  (E.boost i.succ j).trans (E.entry_k i j)
theorem entry_r (i l j : Fin 3) : E.A i.succ l.succ j.succ = E.r i l j := rfl

theorem c_zero : E.c 0 = 0 := by
  rw [c, Fin.sum_univ_succ, E.diag, zero_add, E.maximal]

theorem c_succ (j : Fin 3) : E.c j.succ = E.a j - E.β j := by
  rw [c, Fin.sum_univ_succ, E.entry_0i, β, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg (E.a j + ·) (Finset.sum_congr rfl fun i _ => E.r_skew i i j)

/-- The bracket of the normal with a spatial frame field. -/
theorem time_space (i : Fin 3) (f : B) :
    E.T (E.d i f) = E.d i (E.T f) + E.a i * E.T f + ∑ l, E.R i l * E.d l f := by
  have h := E.bracket 0 i.succ f
  rw [Fin.sum_univ_succ, E.entry_0i, E.diag, sub_zero] at h
  simp only [E.entry_ij, E.entry_k, sub_neg_eq_add] at h
  have hs : ∑ l, E.R i l * E.d l f = ∑ l, (E.q l i + E.k i l) * E.D l.succ f :=
    Finset.sum_congr rfl fun l _ => by rw [R, d, add_comm]
  rw [hs]
  change E.D 0 (E.D i.succ f) = E.D i.succ (E.D 0 f) + E.a i * E.D 0 f + _
  linear_combination h

/-- Spatial frame brackets have no normal component. -/
theorem space_space (i j : Fin 3) (f : B) :
    E.d i (E.d j f) = E.d j (E.d i f) + ∑ l, (E.r i l j - E.r j l i) * E.d l f := by
  have h := E.bracket i.succ j.succ f
  rw [Fin.sum_univ_succ, E.entry_k', E.entry_k', E.k_symm j i, sub_self, zero_mul, zero_add] at h
  change E.D i.succ (E.D j.succ f) = E.D j.succ (E.D i.succ f) + _
  exact eq_add_of_sub_eq' h

/-- Ricci trace of Cartan's expression. All terms quadratic in the
connection except the first group are symmetric. -/
theorem ricci_formula (μ ν : Fin 4) :
    ∑ l, E.F l μ l ν = (∑ l, (E.D l (E.A μ l ν) + E.c l * E.A μ l ν)) - E.D μ (E.c ν) -
      ∑ l, ∑ κ, E.A l κ μ * E.A κ l ν := by
  have he (l : Fin 4) : E.F l μ l ν = E.D l (E.A μ l ν) - E.D μ (E.A l l ν) -
      ∑ κ, (E.A l κ μ - E.A μ κ l) * E.A κ l ν +
        ((∑ κ, E.A l l κ * E.A μ κ ν) - ∑ κ, E.A μ l κ * E.A l κ ν) := by
    simp only [F, cartanForm, Ring.lie_def, Matrix.add_apply, Matrix.sub_apply, matD_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hc : ∑ l, ∑ κ, E.A l l κ * E.A μ κ ν = ∑ κ, E.c κ * E.A μ κ ν := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => by rw [c, Finset.sum_mul]
  have hx : ∑ l, ∑ κ, E.A μ κ l * E.A κ l ν = ∑ l, ∑ κ, E.A μ l κ * E.A l κ ν :=
    Finset.sum_comm
  simp only [he, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hc, hx]
  rw [c, map_sum]
  ring

/-- Symmetry of the Ricci trace in terms of the connection trace. -/
theorem ricci_skew (μ ν : Fin 4) :
    E.D ν (E.c μ) + ∑ l, (E.D l (E.A μ l ν) + E.c l * E.A μ l ν) =
      E.D μ (E.c ν) + ∑ l, (E.D l (E.A ν l μ) + E.c l * E.A ν l μ) := by
  have h : ∑ l, E.F l μ l ν = ∑ l, E.F l ν l μ := E.ricci μ ν
  have hs : ∑ l, ∑ κ, E.A l κ μ * E.A κ l ν = ∑ l, ∑ κ, E.A l κ ν * E.A κ l μ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [E.ricci_formula, E.ricci_formula, hs] at h
  linear_combination h

end FrameAlgebra
end Curvature.Connection
