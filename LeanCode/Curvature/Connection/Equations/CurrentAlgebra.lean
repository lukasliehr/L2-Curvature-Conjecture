import Curvature.Connection.Equations.Derived

/-!
# The current in a frame algebra

The algebraic part of Definition `st:x3-040:current` and Lemma
`st:connection:current-lemma`. The Yang--Mills equation turns the divergence
of the curvature difference into the current. Each matrix entry of the
difference is an alternating array, so its double divergence vanishes.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

/-- External divergence of a matrix-valued two-form in the frame. -/
def dtwoM (h : Fin 4 → Fin 4 → Mat₄ B) (ν : Fin 4) : Mat₄ B :=
  ∑ μ, sign μ • (matD (E.D μ) (h μ ν) - ∑ l, E.A μ l μ • h l ν - ∑ l, E.A μ l ν • h μ l)

/-- External divergence of a matrix-valued one-form in the frame. -/
def ddivM (w : Fin 4 → Mat₄ B) : Mat₄ B :=
  ∑ μ, sign μ • (matD (E.D μ) (w μ) - ∑ l, E.A μ l μ • w l)

theorem dtwoM_apply (h : Fin 4 → Fin 4 → Mat₄ B) (ν u v : Fin 4) :
    E.dtwoM h ν u v = E.dtwo (fun μ κ => h μ κ u v) ν := by
  simp only [dtwoM, dtwo, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, matD_apply,
    smul_eq_mul]

theorem ddivM_apply (w : Fin 4 → Mat₄ B) (u v : Fin 4) :
    E.ddivM w u v = E.ddiv fun μ => w μ u v := by
  simp only [ddivM, ddiv, dOne, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, matD_apply,
    smul_eq_mul]

theorem ddivM_split (w : Fin 4 → Mat₄ B) :
    E.ddivM w = -matD E.T (w 0) + E.divM (fun i => w i.succ) + ∑ i, E.a i • w i.succ := by
  ext u v
  rw [E.ddivM_apply, E.ddiv_split]
  simp only [Matrix.add_apply, Matrix.neg_apply, matD_apply, E.divM_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]

theorem dtwoM_sub (h h' : Fin 4 → Fin 4 → Mat₄ B) (ν : Fin 4) :
    E.dtwoM (fun μ κ => h μ κ - h' μ κ) ν = E.dtwoM h ν - E.dtwoM h' ν := by
  simp only [dtwoM, map_sub, smul_sub, Finset.sum_sub_distrib]
  abel

/-- The commutator of the raised connection with the curvature. -/
def contraction (ν : Fin 4) : Mat₄ B := ∑ μ, sign μ • ⁅E.A μ, E.F μ ν⁆

/-- The current of the connection. -/
def J (ν : Fin 4) : Mat₄ B := -E.dtwoM E.W ν - E.contraction ν

/-- The two vacuum equations used in Section 37. -/
structure Vacuum : Prop where
  ricci (μ ν : Fin 4) : ∑ l, E.F l μ l ν = 0
  yang (ν : Fin 4) : E.dtwoM E.F ν + E.contraction ν = 0

variable {E}

theorem Vacuum.divergence (h : E.Vacuum) (ν : Fin 4) : E.dtwoM E.H ν = E.J ν := by
  have hh : E.dtwoM E.H ν = E.dtwoM E.F ν - E.dtwoM E.W ν := E.dtwoM_sub E.F E.W ν
  rw [hh, J, eq_neg_of_add_eq_zero_left (h.yang ν)]
  abel

/-- Conservation of the current in every matrix entry. -/
theorem Vacuum.conservation (h : E.Vacuum) : E.ddivM E.J = 0 := by
  ext u v
  have he : (fun ν => E.J ν u v) = E.dtwo fun μ κ => E.H μ κ u v :=
    funext fun ν => by rw [← h.divergence, E.dtwoM_apply]
  have hs (μ κ : Fin 4) : E.H μ κ u v = -E.H κ μ u v :=
    congrArg (fun U : Mat₄ B => U u v) (E.H_skew μ κ)
  rw [E.ddivM_apply, he, E.conservation _ hs]
  rfl

/-- The normal derivative of the temporal component of the current. -/
theorem Vacuum.T_J (h : E.Vacuum) :
    matD E.T (E.J 0) = E.divM (fun i => E.J i.succ) + ∑ i, E.a i • E.J i.succ := by
  have hc := h.conservation
  rw [E.ddivM_split, add_assoc, neg_add_eq_zero] at hc
  exact hc

end Curvature.Connection.FrameAlgebra
