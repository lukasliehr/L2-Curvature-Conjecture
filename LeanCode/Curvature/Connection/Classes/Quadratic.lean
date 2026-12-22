import Curvature.Connection.Classes.Family
import Curvature.Connection.Equations.Coulomb

/-!
# Quadratic expressions in the connection

Membership of the elementary connection coefficients in their classes, used
by Lemma `st:connection:commutator` and all later source formulas. In a
Coulomb frame with vanishing momentum the matrices `S` and `Π` are quadratic
with real coefficients.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

open Family

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)
    (K : Type*) [CommRing K] [Algebra K B]

variable {E K} in
theorem mem_mul {S S' : Family} {x y : B} (hx : x ∈ E.cls K S) (hy : y ∈ E.cls K S') :
    x * y ∈ E.cls K (S * S') := by
  rw [E.cls_prod]
  exact Submodule.mul_mem_mul hx hy

variable {E K} in
theorem mem_left {S S' : Family} {x : B} (hx : x ∈ E.cls K S) : x ∈ E.cls K (S + S') := by
  rw [E.cls_union]
  exact Submodule.mem_sup_left hx

variable {E K} in
theorem mem_right {S S' : Family} {x : B} (hx : x ∈ E.cls K S') : x ∈ E.cls K (S + S') := by
  rw [E.cls_union]
  exact Submodule.mem_sup_right hx

variable {E K} in
/-- Entries of a matrix product. -/
theorem mem_matrix {S S' : Family} {U V : Mat₄ B} (hU : ∀ u v, U u v ∈ E.cls K S)
    (hV : ∀ u v, V u v ∈ E.cls K S') (u v : Fin 4) : (U * V) u v ∈ E.cls K (S * S') := by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun l _ => mem_mul (hU u l) (hV l v)

variable {E K} in
/-- Entries of a matrix bracket. -/
theorem mem_lie {S S' : Family} {U V : Mat₄ B} (hU : ∀ u v, U u v ∈ E.cls K S)
    (hV : ∀ u v, V u v ∈ E.cls K S') (u v : Fin 4) : ⁅U, V⁆ u v ∈ E.cls K (S * S') := by
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun l _ => mem_mul (hU u l) (hV l v))
    (Submodule.sum_mem _ fun l _ => by rw [mul_comm]; exact mem_mul (hU l v) (hV u l))

theorem space_mem (i : Fin 3) (u v : Fin 4) : E.A i.succ u v ∈ E.cls K space :=
  E.value_mem K space (i, u, v)
theorem time_mem (u v : Fin 4) : E.A 0 u v ∈ E.cls K time := E.value_mem K time (u, v)
theorem accel_mem (i : Fin 3) : E.a i ∈ E.cls K accel := E.value_mem K accel i
theorem a_mem (i : Fin 3) : E.a i ∈ E.cls K time := E.time_mem K i.succ 0

theorem k_mem (i j : Fin 3) : E.k i j ∈ E.cls K space :=
  Submodule.neg_mem _ (E.space_mem K i j.succ 0)
theorem r_mem (i l j : Fin 3) : E.r i l j ∈ E.cls K space := E.space_mem K i l.succ j.succ
theorem q_mem (l j : Fin 3) : E.q l j ∈ E.cls K time := E.time_mem K l.succ j.succ
theorem β_mem (l : Fin 3) : E.β l ∈ E.cls K space := Submodule.sum_mem _ fun i _ => E.r_mem K i l i

theorem A_mem (μ u v : Fin 4) : E.A μ u v ∈ E.cls K conn := by
  cases μ using Fin.cases with
  | zero => exact mem_right (E.time_mem K u v)
  | succ i => exact mem_left (E.space_mem K i u v)

theorem R_mem (i l : Fin 3) : E.R i l ∈ E.cls K conn :=
  Submodule.add_mem _ (mem_left (E.k_mem K i l)) (mem_right (E.q_mem K l i))

/-- The contraction of the connection with itself is quadratic. -/
theorem square_mem (u v : Fin 4) : E.square u v ∈ E.cls K (conn * conn) := by
  rw [square, Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply]
  exact Submodule.add_mem _ (Submodule.neg_mem _ (mem_matrix (E.A_mem K 0) (E.A_mem K 0) u v))
    (Submodule.sum_mem _ fun i _ => mem_matrix (E.A_mem K _) (E.A_mem K _) u v)

variable {E}

/-- In a Coulomb frame with zero momentum, `S` is quadratic in the spatial connection. -/
theorem S_mem (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (u v : Fin 4) :
    E.S u v ∈ E.cls K (space * space) := by
  have hb (j : Fin 3) : E.S 0 j.succ ∈ E.cls K (space * space) := by
    rw [E.S_product hm]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun m _ =>
      mem_mul (E.space_mem K i m.succ 0) (E.space_mem K i m.succ j.succ)
  cases u using Fin.cases with
  | zero =>
    cases v using Fin.cases with
    | zero => rw [E.S_zero]; exact Submodule.zero_mem _
    | succ j => exact hb j
  | succ i =>
    cases v using Fin.cases with
    | zero => rw [E.S_symm]; exact hb i
    | succ j => rw [hc]; exact Submodule.zero_mem _

/-- In a Coulomb frame with zero momentum, `Π` is quadratic. -/
theorem P_mem (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (u v : Fin 4) :
    E.P u v ∈ E.cls K (conn * conn) := by
  have hs : E.cls K (space * space) ≤ E.cls K (conn * conn) := by
    rw [E.cls_prod, E.cls_prod, E.cls_union]
    exact mul_le_mul' le_sup_left le_sup_left
  rw [P, Matrix.add_apply, Matrix.sum_apply]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) (hs (S_mem K hc hm u v))
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mem_mul (mem_right (E.a_mem K i)) (E.A_mem K _ u v)

end Curvature.Connection.FrameAlgebra
