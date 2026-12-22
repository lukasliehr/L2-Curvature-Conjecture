import Curvature.Connection.Equations.Coulomb

/-!
# Lapse equations in a frame algebra

The algebraic parts of Lemmas `st:fm040-1:lapse` and
`st:connection:T-Delta-lemma` and of Proposition `st:connection:Tn-prop`.
The temporal Ricci entry gives the lapse equation. The mixed Ricci entry
determines the normal derivative of the trace `β` once the momentum
vanishes, so the commutator with the leaf Laplacian needs no separate
Jacobi identity.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The square sum of the second fundamental form. -/
def kk : B := ∑ i, ∑ j, E.k i j ^ 2

/-- The leaf Hessian. -/
def hessLeaf (f : B) (i j : Fin 3) : B := E.d i (E.d j f) - ∑ l, E.r i l j * E.d l f

/-- The electric curvature. -/
def el (i j : Fin 3) : B := E.F j.succ 0 i.succ 0

theorem lap_apply (f : B) : E.lap f = ∑ i, E.d i (E.d i f) - ∑ l, E.β l * E.d l f := rfl

theorem d_n (i : Fin 3) : E.d i E.n = E.n * E.a i := E.lapse i

/-- The temporal Ricci entry. -/
theorem ricci_time : ∑ l, E.F l 0 l 0 =
    ∑ i, (E.d i (E.a i) + E.a i ^ 2 - E.β i * E.a i) - E.kk := by
  have hk : ∑ i, ∑ j, E.k i j * E.k j i = E.kk :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [E.k_symm j i, sq]
  rw [E.ricci_formula, E.c_zero, map_zero, sub_zero]
  simp only [Fin.sum_univ_succ (n := 3), E.entry_00, E.entry_k, E.entry_i0, E.c_zero, E.c_succ,
    mul_zero, zero_mul, map_zero, add_zero, zero_add, mul_neg, neg_mul, neg_neg,
    Finset.sum_const_zero, hk]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    change E.d i (E.a i) + _ = _
    ring

/-- The lapse equation. -/
theorem lap_n : E.lap E.n = E.n * (E.kk + ∑ l, E.F l 0 l 0) := by
  rw [E.ricci_time, add_sub_cancel, E.lap_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [E.d_n, der_mul]; ring

theorem Vacuum.lap_n {E : FrameAlgebra B} (h : Vacuum E) : E.lap E.n = E.n * E.kk := by
  rw [E.lap_n, h.ricci, add_zero]

variable {E}

/-- The trace of the acceleration derivative under the lapse equation. -/
theorem accel_trace (hn : E.lap E.n = E.n * E.kk) :
    ∑ i, (E.d i (E.a i) + E.a i ^ 2 - E.β i * E.a i) = E.kk := by
  have h := E.lap_n
  rw [hn, E.ricci_time, add_sub_cancel] at h
  exact ((Units.mul_right_inj E.n).mp h).symm

/-- The normal derivative of the trace of the spatial connection. -/
theorem T_β (hm : ∀ l, E.momentum l = 0) (l : Fin 3) : E.T (E.β l) =
    ∑ i, E.d i (E.q l i) + ∑ i, (E.a i - E.β i) * E.q l i - ∑ i, E.a i * E.k i l -
      ∑ i, ∑ m, E.k i m * E.r i m l := by
  have hr : ∑ κ, E.F κ 0 κ l.succ = 0 :=
    (E.ricci 0 l.succ).trans ((E.momentum_ricci l).trans (by rw [hm, neg_zero]))
  rw [E.ricci_formula] at hr
  have h1 : ∑ i : Fin 3, E.d i (E.q i l) = -∑ i, E.d i (E.q l i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [E.q_skew i l, map_neg]
  have h2 : ∑ i : Fin 3, (E.a i - E.β i) * E.q i l = -∑ i, (E.a i - E.β i) * E.q l i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [E.q_skew i l, mul_neg]
  have h3 : ∑ i : Fin 3, ∑ m : Fin 3, E.k i m * E.r m i l = ∑ i, ∑ m, E.k i m * E.r i m l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by rw [E.k_symm]
  simp only [Fin.sum_univ_succ (n := 3), E.entry_00, E.entry_k, E.entry_k', E.entry_i0,
    E.entry_0i, E.entry_ij, E.entry_r, E.c_zero, E.c_succ, zero_mul, add_zero,
    zero_add, mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hr
  change E.T (E.a l) + (∑ i, E.d i (E.q i l) + ∑ i, (E.a i - E.β i) * E.q i l) -
    E.T (E.a l - E.β l) - _ = 0 at hr
  rw [h1, h2, h3, map_sub] at hr
  linear_combination hr

/-- A contraction of a skew matrix with a symmetric one vanishes. -/
theorem skew_contraction (U V : Fin 3 → Fin 3 → B) (hU : ∀ i j, U i j = -U j i)
    (hV : ∀ i j, V i j = V j i) : ∑ i, ∑ j, U i j * V i j = 0 := by
  refine skew_zero ?_
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hU, hV, neg_mul]

/-- The normal derivative of the leaf Laplacian. -/
theorem T_lap (hm : ∀ l, E.momentum l = 0) (hn : E.lap E.n = E.n * E.kk) (f : B) :
    E.T (E.lap f) - E.lap (E.T f) = 2 * ∑ i, ∑ j, E.k i j * E.hessLeaf f i j +
      2 * ∑ i, E.a i * E.d i (E.T f) + E.kk * E.T f +
      2 * ∑ i, ∑ j, E.k i j * E.a i * E.d j f := by
  have hq : ∑ i, ∑ l, E.q l i * (E.d i (E.d l f) + E.d l (E.d i f)) = 0 :=
    skew_contraction (fun i l => E.q l i) (fun i l => E.d i (E.d l f) + E.d l (E.d i f))
      (fun i l => E.q_skew l i) fun i l => add_comm _ _
  have hk : ∑ i, ∑ l, E.k i l * E.d l (E.d i f) = ∑ i, ∑ l, E.k i l * E.d i (E.d l f) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [E.k_symm]
  have hR : ∑ i, ∑ l, E.R i l * (E.d i (E.d l f) + E.d l (E.d i f)) =
      2 * ∑ i, ∑ l, E.k i l * E.d i (E.d l f) := by
    simp only [R, add_mul, Finset.sum_add_distrib, mul_add, hk]
    simp only [mul_add, Finset.sum_add_distrib] at hq
    linear_combination hq
  have hβ : ∑ l, E.T (E.β l) * E.d l f =
      ∑ i, ∑ l, (E.d i (E.R i l) + E.a i * E.R i l - E.β i * E.R i l) * E.d l f -
        2 * ∑ i, ∑ l, E.k i l * E.a i * E.d l f +
        2 * ∑ i, ∑ j, E.k i j * ∑ l, E.r i l j * E.d l f := by
    have hr : ∑ i, ∑ j, E.k i j * ∑ l, E.r i l j * E.d l f =
        -∑ l, (∑ i, ∑ m, E.k i m * E.r i m l) * E.d l f := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [E.r_skew i l j]
      ring
    rw [hr, Finset.sum_comm (f := fun i l => _ * E.d l f),
      Finset.sum_comm (f := fun i l => E.k i l * E.a i * E.d l f), Finset.mul_sum, mul_neg,
      Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hd := sub_eq_zero.mp (hm l)
    have hc : ∑ i, ∑ m, E.r i m l * E.k i m = ∑ i, ∑ m, E.k i m * E.r i m l :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [hc] at hd
    have hs : ∑ i, E.k i l * E.a i * E.d l f = (∑ i, E.a i * E.k i l) * E.d l f := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [E.T_β hm, ← Finset.sum_mul, hs]
    simp only [R, map_add, mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linear_combination (-E.d l f) * hd
  have ha := congrArg (· * E.T f) (accel_trace hn)
  have hi (i : Fin 3) : E.T (E.d i (E.d i f)) - E.T (E.β i * E.d i f) -
      (E.d i (E.d i (E.T f)) - E.β i * E.d i (E.T f)) =
      (E.d i (E.a i) + E.a i ^ 2 - E.β i * E.a i) * E.T f + 2 * (E.a i * E.d i (E.T f)) +
        ∑ l, (E.d i (E.R i l) + E.a i * E.R i l - E.β i * E.R i l) * E.d l f +
        ∑ l, E.R i l * (E.d i (E.d l f) + E.d l (E.d i f)) - E.T (E.β i) * E.d i f := by
    simp only [E.time_space, map_add, map_sum, der_mul, add_mul, sub_mul, mul_add,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    ring
  have hs := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hi i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul,
    Finset.sum_mul] at ha
  rw [E.lap_apply, E.lap_apply, map_sub, map_sum, map_sum]
  simp only [hessLeaf, mul_sub, Finset.sum_sub_distrib]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs hβ ⊢
  linear_combination hs + ha + hR - hβ

/-- The electric curvature through the acceleration and the second form. -/
theorem el_formula (i j : Fin 3) : E.el i j = E.d j (E.a i) + E.a i * E.a j -
    ∑ l, E.r j l i * E.a l + E.T (E.k j i) - ∑ l, (E.k j l + E.q l j) * E.k l i +
      ∑ l, E.q i l * E.k j l := by
  have hr : ∑ l, E.r j i l * E.a l = -∑ l, E.r j l i * E.a l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [E.r_skew j i l, neg_mul]
  simp only [el, F, cartanForm, Ring.lie_def, Matrix.add_apply, Matrix.sub_apply, matD_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_succ (n := 3), E.entry_00, E.entry_k, E.entry_i0, E.entry_0i, E.entry_ij,
    E.entry_r, mul_zero, zero_add, map_neg, zero_sub, mul_neg, neg_mul, sub_neg_eq_add,
    Finset.sum_neg_distrib, hr]
  change E.d j (E.a i) + E.T (E.k j i) -
    (-(E.a j * E.a i) + -∑ l, (-E.k j l - E.q l j) * E.k l i) + _ = _
  simp only [sub_mul, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

theorem hess_n (i j : Fin 3) : E.hessLeaf E.n i j =
    E.n * (E.d i (E.a j) + E.a i * E.a j - ∑ l, E.r i l j * E.a l) := by
  have h : ∑ l, E.r i l j * (E.n * E.a l) = E.n * ∑ l, E.r i l j * E.a l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [hessLeaf, E.d_n, der_mul, h]
  ring

/-- The normal derivative of the second fundamental form, contracted with it. -/
theorem k_evolution_trace : E.n * ∑ i, ∑ j, E.k i j * E.T (E.k i j) =
    E.n * ∑ i, ∑ j, E.k i j * E.el i j - ∑ i, ∑ j, E.k i j * E.hessLeaf E.n i j +
      E.n * ∑ i, ∑ j, ∑ l, E.k i j * E.k j l * E.k l i := by
  have h1 : ∑ i, ∑ j, E.k i j * (E.d j (E.a i) + E.a i * E.a j - ∑ l, E.r j l i * E.a l) =
      ∑ i, ∑ j, E.k i j * (E.d i (E.a j) + E.a i * E.a j - ∑ l, E.r i l j * E.a l) := by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [E.k_symm i j, mul_comm (E.a i)]
  have h2 : ∑ i, ∑ j, E.k i j * E.T (E.k j i) = ∑ i, ∑ j, E.k i j * E.T (E.k i j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [E.k_symm j i]
  have h3 : ∑ i, ∑ j, E.k i j * ∑ l, E.q l j * E.k l i = 0 := by
    have h := skew_contraction (fun l j => E.q l j) (fun l j => ∑ i, E.k i j * E.k l i)
      E.q_skew fun l j => Finset.sum_congr rfl fun i _ => by
        rw [E.k_symm i j, E.k_symm l i, mul_comm]
    rw [← h]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun l j => ∑ i, E.q l j * (E.k i j * E.k l i)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have h4 : ∑ i, ∑ j, E.k i j * ∑ l, E.q i l * E.k j l = 0 := by
    have h := skew_contraction (fun i l => E.q i l) (fun i l => ∑ j, E.k i j * E.k j l)
      E.q_skew fun i l => Finset.sum_congr rfl fun j _ => by
        rw [E.k_symm i j, E.k_symm j l, mul_comm]
    rw [← h]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have he : ∑ i, ∑ j, E.k i j * E.el i j =
      ∑ i, ∑ j, E.k i j * (E.d i (E.a j) + E.a i * E.a j - ∑ l, E.r i l j * E.a l) +
        ∑ i, ∑ j, E.k i j * E.T (E.k i j) -
        ∑ i, ∑ j, ∑ l, E.k i j * E.k j l * E.k l i := by
    have hs (i j : Fin 3) : E.k i j * E.el i j =
        E.k i j * (E.d j (E.a i) + E.a i * E.a j - ∑ l, E.r j l i * E.a l) +
          E.k i j * E.T (E.k j i) - ∑ l, E.k i j * E.k j l * E.k l i -
          E.k i j * (∑ l, E.q l j * E.k l i) + E.k i j * ∑ l, E.q i l * E.k j l := by
      simp only [E.el_formula, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, h4]
    ring
  have hh : ∑ i, ∑ j, E.k i j * E.hessLeaf E.n i j = E.n *
      ∑ i, ∑ j, E.k i j * (E.d i (E.a j) + E.a i * E.a j - ∑ l, E.r i l j * E.a l) := by
    simp only [E.hess_n, Finset.mul_sum (s := Finset.univ) (a := (E.n : B)),
      mul_left_comm (E.n : B)]
  rw [he, hh]
  ring

/-- The differentiated lapse equation. -/
theorem Vacuum.lap_T_n (h : Vacuum E) : E.lap (E.T E.n) =
    2 * E.n * ∑ i, ∑ j, E.k i j * E.el i j +
      2 * E.n * ∑ i, ∑ j, ∑ l, E.k i j * E.k j l * E.k l i -
      4 * ∑ i, ∑ j, E.k i j * E.hessLeaf E.n i j - 2 * ∑ i, E.a i * E.d i (E.T E.n) -
      2 * E.n * ∑ i, ∑ j, E.k i j * E.a i * E.a j := by
  have hT := T_lap h.momentum h.lap_n E.n
  have hk : E.T E.kk = 2 * ∑ i, ∑ j, E.k i j * E.T (E.k i j) := by
    simp only [kk, map_sum, sq, der_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have ha : ∑ i, ∑ j, E.k i j * E.a i * E.d j E.n =
      E.n * ∑ i, ∑ j, E.k i j * E.a i * E.a j := by
    simp only [E.d_n, Finset.mul_sum, mul_left_comm (E.n : B)]
  rw [h.lap_n, der_mul, hk, ha] at hT
  linear_combination -hT + 2 * E.k_evolution_trace

end Curvature.Connection.FrameAlgebra
