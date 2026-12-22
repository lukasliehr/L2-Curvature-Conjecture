import Curvature.Connection.Equations.Temporal

/-!
# Component equations in a frame algebra

The algebraic parts of Lemmas `st:connection:TF-lemma` and
`st:connection:J-spatial` and of Proposition `st:connection:q-equation`.
The spatial component of the vacuum divergence determines the normal
derivative of the electric curvature. The momentum identity and the
equation for `T A_i` turn the equation for `A₀` into its divergence form.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The spatial divergence of the curvature on its first slot. -/
def divF (i : Fin 3) : Mat₄ B := ∑ j, matD (E.d j) (E.F j.succ i.succ) -
  ∑ l, E.β l • E.F l.succ i.succ - ∑ j, ∑ l, E.r j l i • E.F j.succ l.succ

theorem F_self (μ : Fin 4) : E.F μ μ = 0 := by
  ext u v
  exact skew_zero (congrArg (fun U : Mat₄ B => U u v) (E.F_skew μ μ))

/-- The spatial component of a divergence, split into its slots. -/
theorem dtwoM_F (i : Fin 3) : E.dtwoM E.F i.succ = -matD E.T (E.F 0 i.succ) + E.divF i +
    ∑ j, E.a j • E.F j.succ i.succ + ∑ j, (E.q j i - E.k i j) • E.F 0 j.succ := by
  have h0 : ∑ l, E.A 0 l 0 • E.F l i.succ = ∑ j, E.a j • E.F j.succ i.succ := by
    rw [Fin.sum_univ_succ, E.entry_00, zero_smul, zero_add]
    rfl
  have h1 : ∑ l, E.A 0 l i.succ • E.F 0 l = ∑ j, E.q j i • E.F 0 j.succ := by
    rw [Fin.sum_univ_succ, E.F_self, smul_zero, zero_add]
    rfl
  have h2 : ∑ j : Fin 3, ∑ l, E.A j.succ l j.succ • E.F l i.succ =
      ∑ l, E.β l • E.F l.succ i.succ := by
    rw [Finset.sum_comm, Fin.sum_univ_succ]
    simp only [← Finset.sum_smul, E.entry_k', E.entry_r, Finset.sum_neg_distrib, E.k_trace,
      neg_zero, zero_smul, zero_add]
    rfl
  have h3 : ∑ j : Fin 3, ∑ l, E.A j.succ l i.succ • E.F j.succ l =
      (∑ j, E.k i j • E.F 0 j.succ) + ∑ j, ∑ l, E.r j l i • E.F j.succ l.succ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_succ, E.entry_k', E.F_skew j.succ 0, neg_smul, smul_neg, neg_neg, E.k_symm]
    rfl
  rw [dtwoM, signed_split, h0, h1]
  simp only [Finset.sum_sub_distrib, h2, h3, divF, sub_smul]
  change -(matD E.T (E.F 0 i.succ) - _ - _) +
    (∑ j, matD (E.d j) (E.F j.succ i.succ) - _ - _) = _
  abel

/-- The normal derivative of the electric components of the curvature. -/
theorem Vacuum.T_F {E : FrameAlgebra B} (h : Vacuum E) (i : Fin 3) :
    matD E.T (E.F 0 i.succ) = E.divF i + ∑ j, E.a j • E.F j.succ i.succ +
      ∑ j, (E.q j i - E.k i j) • E.F 0 j.succ - ⁅E.A 0, E.F 0 i.succ⁆ +
      ∑ j : Fin 3, ⁅E.A j.succ, E.F j.succ i.succ⁆ := by
  have hy := h.yang i.succ
  rw [E.dtwoM_F, contraction, signed_split] at hy
  rw [← sub_eq_zero, ← neg_eq_zero]
  refine Eq.trans ?_ hy
  abel

/-- The spatial components of the current. -/
theorem J_succ (i : Fin 3) : E.J i.succ = ⁅matD E.T (E.A 0), E.A i.succ⁆ - ⁅E.P, E.A i.succ⁆ +
    ⁅E.A 0, matD E.T (E.A i.succ)⁆ - ⁅E.A 0, ∑ l, E.A 0 l i.succ • E.A l⁆ -
    ∑ j : Fin 3, ⁅E.A j.succ, matD (E.d j) (E.A i.succ)⁆ +
    ∑ j : Fin 3, ⁅E.A j.succ, ∑ l, E.A j.succ l i.succ • E.A l⁆ +
    ⁅E.A 0, E.F 0 i.succ⁆ - ∑ j : Fin 3, ⁅E.A j.succ, E.F j.succ i.succ⁆ := by
  rw [J, E.dtwoM_W, contraction, signed_split, signed_split, Q, Bracket.add_left,
    Bracket.neg_left]
  simp only [Bracket.sub_right, Finset.sum_sub_distrib]
  change -(-_ + _ + (-(⁅E.A 0, matD E.T (E.A i.succ)⁆ - _) +
    ((∑ j : Fin 3, ⁅E.A j.succ, matD (E.d j) (E.A i.succ)⁆) - _))) - _ = _
  abel

/-- The undifferentiated term in the divergence form of the equation for `A₀`. -/
def K : Mat₄ B := E.K₀ + (2 : ℝ) • ∑ i, ∑ m, ∑ l, (E.k i m * E.r i m l) • E.A l.succ -
  ∑ i, E.a i • (E.a i • E.A 0 + ∑ l, E.R i l • E.A l.succ) + ∑ i, E.a i • ⁅E.A 0, E.A i.succ⁆

/-- The second form contains no square of the acceleration. -/
theorem K_eq : E.K = ∑ j : Fin 3, E.P j.succ 0 • E.A j.succ -
    ∑ j : Fin 3, E.square j.succ 0 • E.A j.succ - (∑ i, ∑ j, E.k i j ^ 2) • E.A 0 +
    (2 : ℝ) • ∑ i, ∑ m, ∑ l, (E.k i m * E.r i m l) • E.A l.succ -
    ∑ i, E.a i • ∑ l, E.R i l • E.A l.succ + ∑ i, E.a i • ⁅E.A 0, E.A i.succ⁆ := by
  have h : ∑ i, E.a i • E.a i • E.A 0 = (∑ i, E.a i ^ 2) • E.A 0 := by
    simp only [smul_smul, ← sq, ← Finset.sum_smul]
  rw [K, E.K₀_eq]
  simp only [smul_add, Finset.sum_add_distrib, h, sub_smul]
  abel

/-- The divergence form of the equation for the temporal connection. -/
theorem Vacuum.lap_A₀_div {E : FrameAlgebra B} (h : Vacuum E) : E.lapM (E.A 0) =
    matD E.T E.S + E.J 0 - (2 : ℝ) • E.divM E.M - (2 : ℝ) • ∑ i, E.a i • matD (E.d i) (E.A 0) -
      ∑ i, E.a i • E.F 0 i.succ + E.K := by
  have ht : ∑ i, E.a i • matD E.T (E.A i.succ) = ∑ i, E.a i • matD (E.d i) (E.A 0) +
      ∑ i, E.a i • E.F 0 i.succ +
      ∑ i, E.a i • (E.a i • E.A 0 + ∑ l, E.R i l • E.A l.succ) -
      ∑ i, E.a i • ⁅E.A 0, E.A i.succ⁆ := by
    simp only [E.TA, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [smul_add, smul_sub]; abel
  rw [h.lap_A₀, ht, E.M_identity h.momentum, K]
  module

end Curvature.Connection.FrameAlgebra
