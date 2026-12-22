import Curvature.Connection.Equations.CurrentAlgebra

/-!
# Second external derivatives in a frame algebra

The algebraic parts of Lemmas `st:connection:potential` and
`st:connection:commutator`. The commutator of two external derivatives of a
one-form is the curvature acting on its value index. Its signed trace is the
Ricci trace, which vanishes in vacuum. The wave operator on a frame
component is then the divergence of the external derivative with explicit
first-order corrections.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The lowered curvature matrices are skew. -/
theorem F_raise_skew (μ ν i j : Fin 4) : sign j • E.F μ ν i j = -(sign i • E.F μ ν j i) := by
  have hd (μ ν : Fin 4) : sign j • E.D μ (E.A ν i j) = -(sign i • E.D μ (E.A ν j i)) := by
    rw [← Derivation.map_smul, E.raise_skew, map_neg, Derivation.map_smul]
  have hp (μ ν : Fin 4) : sign j • ∑ l, E.A μ i l * E.A ν l j =
      sign i • ∑ l, E.A ν j l * E.A μ l i := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_smul_comm, E.raise_skew ν l j, mul_neg, mul_smul_comm, ← smul_mul_assoc,
      E.raise_skew μ i l, neg_mul, neg_neg, smul_mul_assoc, mul_comm]
  have hs : sign j • ∑ l, (E.A μ l ν - E.A ν l μ) * E.A l i j =
      -(sign i • ∑ l, (E.A μ l ν - E.A ν l μ) * E.A l j i) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by
      rw [← mul_smul_comm, E.raise_skew, mul_neg, mul_smul_comm]
  simp only [F, cartanForm, Ring.lie_def, Matrix.add_apply, Matrix.sub_apply, matD_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, smul_add, smul_sub]
  rw [hd, hd, hs, hp, hp]
  abel

/-- The external derivative of the derivative of a one-form. -/
def hess (w : Fin 4 → B) (μ ν ρ : Fin 4) : B :=
  E.D μ (E.dOne w ν ρ) - ∑ l, E.A μ l ν * E.dOne w l ρ - ∑ l, E.A μ l ρ * E.dOne w ν l

/-- Commuting two external derivatives gives the curvature on the value index. -/
theorem hess_comm (w : Fin 4 → B) (μ ν ρ : Fin 4) :
    E.hess w μ ν ρ = E.hess w ν μ ρ - ∑ κ, E.F μ ν κ ρ * w κ := by
  have hb := E.bracket μ ν (w ρ)
  simp only [sub_mul, Finset.sum_sub_distrib] at hb
  have hF : ∑ κ, E.F μ ν κ ρ * w κ =
      (∑ κ, E.D μ (E.A ν κ ρ) * w κ) - (∑ κ, E.D ν (E.A μ κ ρ) * w κ) -
      ((∑ l, E.A μ l ν * ∑ κ, E.A l κ ρ * w κ) - ∑ l, E.A ν l μ * ∑ κ, E.A l κ ρ * w κ) +
      ((∑ l, E.A ν l ρ * ∑ κ, E.A μ κ l * w κ) - ∑ l, E.A μ l ρ * ∑ κ, E.A ν κ l * w κ) := by
    have h1 (U : Fin 4 → Fin 4 → Fin 4 → B) (V : Fin 4 → B) :
        ∑ l, V l * ∑ κ, U l κ ρ * w κ = ∑ κ, (∑ l, V l * U l κ ρ) * w κ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm
    have h2 (a b : Fin 4) : ∑ l, E.A b l ρ * ∑ κ, E.A a κ l * w κ =
        ∑ κ, (∑ l, E.A a κ l * E.A b l ρ) * w κ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1 E.A fun l => E.A μ l ν, h1 E.A fun l => E.A ν l μ, h2, h2]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [F, cartanForm, Ring.lie_def, Matrix.add_apply, Matrix.sub_apply, matD_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sub_mul, add_mul,
      Finset.sum_sub_distrib]
  rw [hF]
  simp only [hess, dOne, map_sub, map_sum, der_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  linear_combination hb

/-- The trace over the original derivative and the value index commutes with
the new derivative. -/
theorem hess_trace (w : Fin 4 → B) (ν : Fin 4) :
    ∑ μ, sign μ • E.hess w ν μ μ = E.D ν (E.ddiv w) := by
  have hs : ∑ μ, ∑ l, sign μ • (E.A ν l μ * E.dOne w l μ) =
      -∑ μ, ∑ l, sign μ • (E.A ν l μ * E.dOne w μ l) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by
      rw [← smul_mul_assoc, E.raise_skew, neg_mul, smul_mul_assoc]
  simp only [hess, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, hs, ddiv, map_sum,
    Derivation.map_smul]
  abel

/-- The signed trace of the curvature over its first direction and its lower
matrix index is the Ricci trace. -/
theorem F_trace (ν l : Fin 4) :
    ∑ μ, sign μ • E.F μ ν l μ = -(sign l • ∑ μ, E.F μ ν μ l) := by
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ => E.F_raise_skew μ ν l μ

/-- The divergence of the derivative with its two slots exchanged. -/
theorem dtwo_flip (hr : ∀ μ ν, ∑ l, E.F l μ l ν = 0) (w : Fin 4 → B) (ν : Fin 4) :
    E.dtwo (fun μ κ => E.dOne w κ μ) ν = E.D ν (E.ddiv w) := by
  have he : E.dtwo (fun μ κ => E.dOne w κ μ) ν = ∑ μ, sign μ • E.hess w μ ν μ := by
    refine Finset.sum_congr rfl fun μ _ => congrArg (sign μ • ·) ?_
    rw [hess]
    ring
  have hz : ∑ μ, sign μ • ∑ κ, E.F μ ν κ μ * w κ = 0 := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun κ _ => ?_
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul, E.F_trace, hr, smul_zero, neg_zero, zero_mul]
  rw [he, ← E.hess_trace]
  simp only [E.hess_comm w _ ν, smul_sub, Finset.sum_sub_distrib, hz, sub_zero]

theorem dtwo_sub (h h' : Fin 4 → Fin 4 → B) (ν : Fin 4) :
    E.dtwo (fun μ κ => h μ κ - h' μ κ) ν = E.dtwo h ν - E.dtwo h' ν := by
  simp only [dtwo, map_sub, mul_sub, Finset.sum_sub_distrib, smul_sub]
  abel

/-- The divergence of the antisymmetrized derivative of a one-form. -/
theorem curl_divergence (hr : ∀ μ ν, ∑ l, E.F l μ l ν = 0) (w : Fin 4 → B) (ν : Fin 4) :
    E.dtwo (fun μ κ => E.dOne w μ κ - E.dOne w κ μ) ν =
      E.dtwo (E.dOne w) ν - E.D ν (E.ddiv w) := by
  rw [E.dtwo_sub (E.dOne w) fun μ κ => E.dOne w κ μ, E.dtwo_flip hr]

/-- The external derivative of a differential is symmetric. -/
theorem dOne_symm (f : B) (μ ν : Fin 4) :
    E.dOne (fun l => E.D l f) μ ν = E.dOne (fun l => E.D l f) ν μ := by
  have h := E.bracket μ ν f
  simp only [sub_mul, Finset.sum_sub_distrib] at h
  rw [dOne, dOne]
  linear_combination h

theorem Q_apply (u v : Fin 4) : E.Q u v = E.ddiv fun μ => E.A μ u v := by
  rw [E.ddiv_split, Q, P, S]
  simp only [Matrix.add_apply, Matrix.neg_apply, matD_apply, E.divM_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

theorem square_apply (u v : Fin 4) :
    E.square u v = ∑ μ, sign μ • ∑ l, E.A μ u l * E.A μ l v := by
  rw [Fin.sum_univ_succ (n := 3)]
  simp only [square, Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.mul_apply,
    sign_zero, sign_succ, one_smul, neg_smul]

/-- The wave operator on a component of a one-form. -/
theorem box_component (w : Fin 4 → B) (ν : Fin 4) :
    E.box (w ν) = E.dtwo (E.dOne w) ν +
      2 * ∑ μ, sign μ • ∑ l, E.A μ l ν * E.D μ (w l) +
      ∑ l, (E.Q l ν - E.square l ν) * w l := by
  have hq : ∑ l, E.Q l ν * w l =
      ∑ μ, sign μ • ∑ l, (E.D μ (E.A μ l ν) - ∑ κ, E.A μ κ μ * E.A κ l ν) * w l := by
    simp only [E.Q_apply, ddiv, dOne, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
    exact Finset.sum_comm
  have hs : ∑ l, E.square l ν * w l =
      ∑ μ, sign μ • ∑ κ, E.A μ κ ν * ∑ l, E.A μ l κ * w l := by
    simp only [E.square_apply, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, smul_mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ =>
      congrArg (sign μ • ·) (by ring)
  have h1 (μ : Fin 4) : ∑ κ, E.A μ κ μ * ∑ l, E.A κ l ν * w l =
      ∑ l, (∑ κ, E.A μ κ μ * E.A κ l ν) * w l := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  simp only [sub_mul, Finset.sum_sub_distrib, hq, hs, box, ddiv, dtwo, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [dOne, map_sub, map_sum, der_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_smul_comm, ← Finset.mul_sum, ← smul_sub, ← smul_add]
  exact congrArg (sign μ • ·) (by linear_combination -h1 μ)

/-- The trace of the mixed term of the wave operator. -/
theorem cross_term (w : Fin 4 → B) (ν : Fin 4) :
    ∑ μ, sign μ • ∑ l, E.A μ l ν * E.dOne w μ l =
      (∑ μ, sign μ • ∑ l, E.A μ l ν * E.D μ (w l)) - ∑ l, E.square l ν * w l := by
  have hs : ∑ l, E.square l ν * w l =
      ∑ μ, sign μ • ∑ κ, E.A μ κ ν * ∑ l, E.A μ l κ * w l := by
    simp only [E.square_apply, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, smul_mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ =>
      congrArg (sign μ • ·) (by ring)
  simp only [hs, dOne, mul_sub, Finset.sum_sub_distrib, smul_sub]

/-- The wave operator on a component, with the covariant mixed term. -/
theorem box_component' (w : Fin 4 → B) (ν : Fin 4) :
    E.box (w ν) = E.dtwo (E.dOne w) ν +
      2 * ∑ μ, sign μ • ∑ l, E.A μ l ν * E.dOne w μ l +
      ∑ l, (E.Q l ν + E.square l ν) * w l := by
  rw [E.box_component, E.cross_term]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

namespace Vacuum
variable {E} (h : Vacuum E)
include h

/-- The potential equation for one matrix entry. -/
theorem box_A (ν u v : Fin 4) : E.box (E.A ν u v) = E.D ν (E.Q u v) + E.J ν u v +
    2 * ∑ μ, sign μ • ∑ l, E.A μ l ν * E.D μ (E.A l u v) +
    ∑ l, (E.Q l ν - E.square l ν) * E.A l u v := by
  have he : E.J ν u v =
      E.dtwo (fun μ κ => E.dOne (fun l => E.A l u v) μ κ - E.dOne (fun l => E.A l u v) κ μ) ν := by
    rw [← h.divergence, E.dtwoM_apply]
    refine congrArg (fun U => E.dtwo U ν) (funext fun μ => funext fun κ => ?_)
    simp only [H, W, F, cartanForm, Matrix.add_apply, Matrix.sub_apply, matD_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dOne, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [E.box_component (fun l => E.A l u v) ν, he, E.curl_divergence h.ricci, E.Q_apply]
  ring

/-- The wave operator and a frame derivative. -/
theorem box_derivative (ν : Fin 4) (f : B) : E.box (E.D ν f) = E.D ν (E.box f) +
    2 * ∑ μ, sign μ • ∑ l, E.A μ l ν * E.D μ (E.D l f) +
    ∑ l, (E.Q l ν - E.square l ν) * E.D l f := by
  have hs : E.dOne (fun l => E.D l f) = fun μ κ => E.dOne (fun l => E.D l f) κ μ :=
    funext fun μ => funext fun κ => E.dOne_symm f μ κ
  rw [E.box_component (fun l => E.D l f) ν, hs, E.dtwo_flip h.ricci]
  rfl

end Vacuum
end Curvature.Connection.FrameAlgebra
