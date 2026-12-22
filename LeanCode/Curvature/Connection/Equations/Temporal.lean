import Curvature.Connection.Equations.Bracket
import Curvature.Connection.Equations.Coulomb
import Curvature.Connection.Equations.CurrentExpansion

/-!
# The elliptic equation for the temporal connection

Proposition `st:connection:A0`, parts (a) and (b), in a frame algebra. The
temporal component of the potential equation and the splitting of the wave
operator cancel both the second normal derivative of `A₀` and all terms
with the normal derivative of the acceleration. The current has no
derivative of `A₀` along the normal.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The undifferentiated term in the equation for `A₀`. -/
def K₀ : Mat₄ B := ∑ l, E.P l 0 • E.A l - ∑ l, E.square l 0 • E.A l

theorem P_zero : E.P 0 0 = 0 := by
  simp only [P, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, E.entry_00, smul_zero,
    Finset.sum_const_zero, E.S_zero, add_zero]

/-- A column zero entry of the contraction uses only spatial middle indices. -/
theorem square_column (u : Fin 4) : E.square u 0 =
    -(∑ h : Fin 3, E.A 0 u h.succ * E.a h) -
      ∑ i : Fin 3, ∑ h : Fin 3, E.A i.succ u h.succ * E.k i h := by
  simp only [square, Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.mul_apply,
    Fin.sum_univ_succ (n := 3), E.entry_00, E.entry_i0, E.entry_k, mul_zero, zero_add, mul_neg,
    Finset.sum_neg_distrib]
  ring

theorem square_zero : E.square 0 0 = -(∑ j, E.a j ^ 2) + ∑ i, ∑ j, E.k i j ^ 2 := by
  simp only [E.square_column, E.entry_0i, E.entry_k', neg_mul, Finset.sum_neg_distrib, sq,
    sub_neg_eq_add]

/-- The second form of the undifferentiated term. -/
theorem K₀_eq : E.K₀ = ∑ j : Fin 3, E.P j.succ 0 • E.A j.succ -
    ∑ j : Fin 3, E.square j.succ 0 • E.A j.succ +
      (∑ j, E.a j ^ 2 - ∑ i, ∑ j, E.k i j ^ 2) • E.A 0 := by
  rw [K₀, Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun l => E.square l 0 • E.A l), E.P_zero,
    E.square_zero]
  module

theorem T_Q (u v : Fin 4) : E.T (E.Q u v) = -E.T (E.T (E.A 0 u v)) +
    ∑ i, (E.T (E.a i) * E.A i.succ u v + E.a i * E.T (E.A i.succ u v)) + E.T (E.S u v) := by
  simp only [Q, P, Matrix.add_apply, Matrix.neg_apply, matD_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_neg, map_sum, der_mul]
  ring

theorem Q_column (l : Fin 4) : E.Q l 0 = -E.T (E.A 0 l 0) + E.P l 0 := by
  rw [Q, Matrix.add_apply, Matrix.neg_apply, matD_apply]

/-- The first-order part of the potential equation with temporal value index. -/
theorem first_part (w : Fin 4 → B) : ∑ μ, sign μ • ∑ l, E.A μ l 0 * E.D μ (w l) =
    -(∑ j, E.a j * E.T (w j.succ)) - ∑ i, ∑ l, E.k i l * E.d i (w l.succ) := by
  simp only [Fin.sum_univ_succ (n := 3), sign_zero, sign_succ, one_smul, neg_smul, E.entry_00,
    E.entry_i0, E.entry_k, zero_mul, zero_add, neg_mul, Finset.sum_neg_distrib]
  exact (sub_eq_add_neg _ _).symm

/-- A signed trace of matrices split into its temporal and spatial terms. -/
theorem signed_split (U : Fin 4 → Mat₄ B) :
    ∑ μ, sign μ • U μ = -U 0 + ∑ i : Fin 3, U i.succ := by
  simp only [Fin.sum_univ_succ (n := 3), sign_zero, sign_succ, one_smul, neg_smul]

namespace Vacuum
variable {E} (h : Vacuum E)
include h

/-- The elliptic equation for the temporal connection. -/
theorem lap_A₀ : E.lapM (E.A 0) = matD E.T E.S + E.J 0 - ∑ i, E.a i • matD E.T (E.A i.succ) -
    (2 : ℝ) • ∑ i, ∑ l, E.k i l • matD (E.d i) (E.A l.succ) -
    ∑ i, E.a i • matD (E.d i) (E.A 0) + E.K₀ := by
  ext u v
  have hb := h.box_A 0 u v
  rw [E.box_split, E.first_part fun l => E.A l u v] at hb
  change _ = E.T (E.Q u v) + _ + _ + _ at hb
  have hc : ∑ l, (E.Q l 0 - E.square l 0) * E.A l u v =
      -(∑ j, E.T (E.a j) * E.A j.succ u v) + E.K₀ u v := by
    have hq : ∑ l, E.T (E.A 0 l 0) * E.A l u v = ∑ j, E.T (E.a j) * E.A j.succ u v := by
      rw [Fin.sum_univ_succ, E.entry_00, map_zero, zero_mul, zero_add]
      rfl
    simp only [E.Q_column, sub_mul, add_mul, neg_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, hq, K₀, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [E.T_Q, hc, Finset.sum_add_distrib] at hb
  have h2 (x : B) : (2 : ℝ) • x = 2 * x := by rw [Algebra.smul_def, map_ofNat]
  simp only [E.lapM_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, matD_apply,
    Matrix.smul_apply, smul_eq_mul, h2]
  linear_combination hb

end Vacuum

/-- The temporal cubic matrix without its vanishing products. -/
theorem cubic_zero : E.cubic 0 = -⁅E.A 0, ∑ j : Fin 3, E.a j • E.A j.succ⁆ +
    ∑ i : Fin 3, ⁅E.A i.succ, (2 : ℝ) • ∑ l, E.A i.succ l 0 • E.A l -
      ∑ l, E.A 0 l i.succ • E.A l - ⁅E.A i.succ, E.A 0⁆⁆ := by
  have h0 : ∑ l, E.A 0 l 0 • E.A l = ∑ j : Fin 3, E.a j • E.A j.succ := by
    rw [Fin.sum_univ_succ, E.entry_00, zero_smul, zero_add]
    rfl
  simp only [cubic, signed_split, h0, Bracket.self, Bracket.zero_right, Bracket.sub_right,
    Bracket.real_right, Finset.sum_sub_distrib, ← Finset.smul_sum]
  module

/-- The temporal current does not contain the normal derivative of `A₀`. -/
theorem J_zero : E.J 0 = -⁅E.P, E.A 0⁆ -
    (2 : ℝ) • ∑ j : Fin 3, ⁅E.A j.succ, matD (E.d j) (E.A 0)⁆ +
    ∑ j : Fin 3, ⁅E.A j.succ, matD E.T (E.A j.succ)⁆ + E.cubic 0 := by
  have hq : ⁅E.Q, E.A 0⁆ = ⁅E.A 0, matD E.T (E.A 0)⁆ + ⁅E.P, E.A 0⁆ := by
    rw [Q, Bracket.add_left, Bracket.neg_left, ← lie_swap]
  rw [E.J_expansion, hq, signed_split, signed_split]
  change -(⁅E.A 0, matD E.T (E.A 0)⁆ + _) - (2 : ℝ) • (-⁅E.A 0, matD E.T (E.A 0)⁆ +
    ∑ j : Fin 3, ⁅E.A j.succ, matD (E.d j) (E.A 0)⁆) + (-⁅E.A 0, matD E.T (E.A 0)⁆ +
    ∑ j : Fin 3, ⁅E.A j.succ, matD E.T (E.A j.succ)⁆) + _ = _
  module

/-- The normal derivative of the acceleration, before division by the lapse. -/
theorem d_T_n (i : Fin 3) :
    E.d i (E.T E.n) = E.n * (E.T (E.a i) - ∑ j, E.R i j * E.a j) := by
  have h := E.time_space i E.n
  have hl (j : Fin 3) : E.d j E.n = E.n * E.a j := E.lapse j
  simp only [hl, der_mul] at h
  have hs : ∑ l, E.R i l * (E.n * E.a l) = E.n * ∑ l, E.R i l * E.a l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hs] at h
  linear_combination -h

/-- The normal derivative of the acceleration. -/
theorem T_a (i : Fin 3) :
    E.T (E.a i) = (E.n⁻¹ : Bˣ) * E.d i (E.T E.n) + ∑ j, E.R i j * E.a j := by
  rw [E.d_T_n, Units.inv_mul_cancel_left, sub_add_cancel]

end Curvature.Connection.FrameAlgebra
