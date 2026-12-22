import Curvature.Connection.Classes.Counted
import Curvature.Connection.Equations.Temporal

/-!
# The number of products in the equation for the temporal connection

The count in Proposition `st:connection:A0`(c) for one frame. Each product
has a factor in the spatial connection or the acceleration. The two such
factors in a cubic product come first. The terms are counted in the order of
the two displays in parts (a) and (b).
-/

open Matrix
open scoped Pointwise
noncomputable section

namespace Curvature.Connection.FrameAlgebra

open Family

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

/-- Spatial connection entries and accelerations. -/
abbrev pot : Family := space + accel

/-- The first derivatives in the equation for the temporal connection. -/
abbrev der : Family := space.d + space.T + time.d

/-- The products in the equation for the temporal connection. -/
abbrev temporalFamily : Family := pot * der + pot * pot * conn

variable {B : Type*} [CommRing B] [Algebra ℝ B] {E : FrameAlgebra B} {N N' : ℕ} {x y : B}

namespace Counted

theorem of_mem {S : Family} (h : x ∈ E.family S) : E.Counted 1 S x := by
  obtain ⟨i, rfl⟩ := h
  exact value i

theorem real_two {S : Family} (h : E.Counted N S x) : E.Counted (2 * N) S ((2 : ℝ) • x) := by
  rw [Algebra.smul_def, map_ofNat]
  exact h.two

theorem sum₂ {S : Family} {f : Fin 3 → Fin 3 → B} (h : ∀ i j, E.Counted N S (f i j)) :
    E.Counted (3 * (3 * N)) S (∑ i, ∑ j, f i j) := sum fun i => sum fun j => h i j

theorem left {S S' : Family} (h : E.Counted N S x) : E.Counted N (S + S') x :=
  h.of_family E.family_left
theorem right {S S' : Family} (h : E.Counted N S' x) : E.Counted N (S + S') x :=
  h.of_family E.family_right

end Counted

section Inclusions
variable (E)

theorem accel_time_family : E.family accel ⊆ E.family time := by
  rintro _ ⟨i, rfl⟩
  exact ⟨(i.succ, 0), rfl⟩
theorem pot_conn : E.family pot ⊆ E.family conn := by
  rw [E.family_union, E.family_union]
  exact Set.union_subset_union_right _ E.accel_time_family
theorem family_mul {S₁ S₂ S₃ S₄ : Family} (h : E.family S₁ ⊆ E.family S₃)
    (h' : E.family S₂ ⊆ E.family S₄) : E.family (S₁ * S₂) ⊆ E.family (S₃ * S₄) := by
  rw [E.family_prod, E.family_prod]
  exact Set.mul_subset_mul h h'
theorem family_assoc (S₁ S₂ S₃ : Family) :
    E.family (S₁ * (S₂ * S₃)) = E.family (S₁ * S₂ * S₃) := by
  simp only [E.family_prod, mul_assoc]

theorem space_pot (i : Fin 3) (u v : Fin 4) : E.Counted 1 pot (E.A i.succ u v) :=
  (Counted.value (S := space) (i, u, v)).left
theorem accel_pot (i : Fin 3) : E.Counted 1 pot (E.a i) := (Counted.value (S := accel) i).right
theorem k_pot (i j : Fin 3) : E.Counted 1 pot (E.k i j) := (E.space_pot i j.succ 0).neg
theorem conn_count (μ u v : Fin 4) : E.Counted 1 conn (E.A μ u v) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  exacts [(Counted.value (S := time) (u, v)).right, (Counted.value (S := space) (i, u, v)).left]
theorem d_space_der (l i : Fin 3) (u v : Fin 4) : E.Counted 1 der (E.d l (E.A i.succ u v)) :=
  (Counted.value (S := space.d) (l, i, u, v)).left.left
theorem T_space_der (i : Fin 3) (u v : Fin 4) : E.Counted 1 der (E.T (E.A i.succ u v)) :=
  (Counted.value (S := space.T) (i, u, v)).right.left
theorem d_time_der (l : Fin 3) (u v : Fin 4) : E.Counted 1 der (E.d l (E.A 0 u v)) :=
  (Counted.value (S := time.d) (l, u, v)).right

end Inclusions

/-- A counted product with a derivative. -/
theorem Counted.quad (h : E.Counted N pot x) (h' : E.Counted N' der y) :
    E.Counted (N * N') temporalFamily (x * y) := (h.mul h').left

/-- A counted cubic product. -/
theorem Counted.cubic (h : E.Counted N (pot * pot) x) (h' : E.Counted N' conn y) :
    E.Counted (N * N') temporalFamily (x * y) := (h.mul h').right

theorem Counted.pot_conn (h : E.Counted N pot x) : E.Counted N conn x := h.of_family E.pot_conn

/-! ### The spatial divergence and the potential -/

/-- Entries of the spatial divergence in a Coulomb frame. -/
theorem S_count (h : Vacuum E) (hc : E.Coulomb) (u v : Fin 4) :
    E.Counted 9 (pot * pot) (E.S u v) ∧ E.Counted 18 (pot * der) (E.T (E.S u v)) := by
  have hb (j : Fin 3) : E.Counted 9 (pot * pot) (E.S 0 j.succ) ∧
      E.Counted 18 (pot * der) (E.T (E.S 0 j.succ)) := by
    rw [E.S_product h.momentum]
    refine ⟨Counted.sum₂ fun i m => (E.space_pot i _ _).mul (E.space_pot i _ _), ?_⟩
    simp only [map_sum, der_mul]
    refine Counted.sum₂ (N := 2) fun i m => ?_
    rw [mul_comm (E.T _)]
    exact ((E.space_pot i _ _).mul (E.T_space_der i _ _)).add
      ((E.space_pot i _ _).mul (E.T_space_der i _ _))
  have hz : E.Counted 9 (pot * pot) (0 : B) ∧ E.Counted 18 (pot * der) (E.T (0 : B)) := by
    rw [map_zero]
    exact ⟨Counted.zero.mono (by norm_num), Counted.zero.mono (by norm_num)⟩
  refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v
  · rwa [E.S_zero]
  · exact hb j
  · rw [E.S_symm]
    exact hb i
  · rwa [hc]

theorem P_count (h : Vacuum E) (hc : E.Coulomb) (u v : Fin 4) :
    E.Counted 12 (pot * pot) (E.P u v) := by
  rw [P, Matrix.add_apply, Matrix.sum_apply]
  exact (Counted.sum (N := 1) fun i => (E.accel_pot i).mul (E.space_pot i u v)).add
    (S_count h hc u v).1

/-! ### The current -/

/-- The inner matrix of the cubic current. -/
theorem inner_count (i : Fin 3) (u v : Fin 4) : E.Counted 20 (pot * conn)
    (((2 : ℝ) • ∑ l, E.A i.succ l 0 • E.A l - ∑ l, E.A 0 l i.succ • E.A l -
      ⁅E.A i.succ, E.A 0⁆) u v) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine (((Counted.sum (N := 1) fun l => (E.space_pot i l 0).mul (E.conn_count l u v)).real_two.sub
    (Counted.sum (N := 1) fun l => ?_)).sub
      (Counted.lie (E.space_pot i) (E.conn_count 0) u v)).mono (by norm_num)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun j => ?_) l
  · rw [E.entry_0i]
    exact (E.accel_pot i).mul (E.conn_count 0 u v)
  · rw [mul_comm]
    exact (E.space_pot j u v).mul (E.conn_count 0 _ _)

theorem cubic_count (u v : Fin 4) : E.Counted 504 temporalFamily (E.cubic 0 u v) := by
  rw [E.cubic_zero, Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply]
  refine Counted.mono (Counted.add (N := 24) (Counted.neg ?_)
    (Counted.sum (N := 160) fun i => ?_)) (by norm_num)
  · rw [lie_swap, Matrix.neg_apply]
    refine ((Counted.lie (N := 3) (S := pot * pot) (fun u v => ?_) (E.conn_count 0) u v).right).neg
    rw [Matrix.sum_apply]
    exact Counted.sum (N := 1) fun j => (E.accel_pot j).mul (E.space_pot j u v)
  · refine Counted.right ?_
    exact (Counted.lie (E.space_pot i) (inner_count i) u v).of_family
      (E.family_assoc pot pot conn).subset

theorem J_count (h : Vacuum E) (hc : E.Coulomb) (u v : Fin 4) :
    E.Counted 672 temporalFamily (E.J 0 u v) := by
  rw [E.J_zero, Matrix.add_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply]
  exact ((((Counted.lie (P_count h hc) (E.conn_count 0) u v).right.neg.sub
    (Counted.sum fun j => (Counted.lie (E.space_pot j)
      (fun u v => E.d_time_der j u v) u v).left).real_two).add
    (Counted.sum fun j => (Counted.lie (E.space_pot j)
      (fun u v => E.T_space_der j u v) u v).left)).add (cubic_count u v)).mono (by norm_num)

/-! ### The undifferentiated matrix -/

theorem square_count (j : Fin 3) (u v : Fin 4) :
    E.Counted 12 temporalFamily (E.square j.succ 0 * E.A j.succ u v) := by
  have h3 {x y z : B} (hx : E.Counted 1 conn x) (hy : E.Counted 1 pot y) (hz : E.Counted 1 pot z) :
      E.Counted 1 temporalFamily (x * y * z) := by
    rw [mul_assoc, mul_comm]
    exact (hy.mul hz).cubic hx
  rw [E.square_column, sub_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
  refine Counted.sub (N := 3) (N' := 9) (Counted.neg (Counted.sum (N := 1) fun l =>
    h3 (E.conn_count 0 _ _) (E.accel_pot l) (E.space_pot j u v)))
    (Counted.sum (k := 3) (N := 3) fun i => ?_)
  rw [Finset.sum_mul]
  exact Counted.sum (N := 1) fun l =>
    h3 (E.conn_count i.succ _ _) (E.k_pot i l) (E.space_pot j u v)

theorem K₀_count (h : Vacuum E) (hc : E.Coulomb) (u v : Fin 4) :
    E.Counted 84 temporalFamily (E.K₀ u v) := by
  rw [E.K₀_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine (((Counted.sum (k := 3) (N := 12) fun j => ?_).sub
    (Counted.sum fun j => square_count j u v)).add
      (Counted.cubic (N := 12) ?_ (E.conn_count 0 u v))).mono (by norm_num)
  · exact (P_count h hc _ _).cubic (E.space_pot j u v).pot_conn
  · simp only [sq]
    exact (Counted.sum (N := 1) fun j => (E.accel_pot j).mul (E.accel_pot j)).sub
      (Counted.sum₂ fun i j => (E.k_pot i j).mul (E.k_pot i j))

/-- Every entry of the Laplacian of the temporal connection is a sum of at
most 810 signed products. -/
theorem temporal_count (h : Vacuum E) (hc : E.Coulomb) (u v : Fin 4) :
    E.Counted 810 temporalFamily (E.lap (E.A 0 u v)) := by
  rw [← E.lapM_apply, h.lap_A₀]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply (r := (2 : ℝ)),
    Matrix.sum_apply]
  exact (((((((S_count h hc u v).2.left.add (J_count h hc u v)).sub
    (Counted.sum fun i => (E.accel_pot i).quad (E.T_space_der i u v))).sub
    (Counted.sum₂ fun i l => (E.k_pot i l).quad (E.d_space_der i l u v)).real_two).sub
    (Counted.sum fun i => (E.accel_pot i).quad (E.d_time_der i u v)))).add
    (K₀_count h hc u v)).mono (by norm_num)

end Curvature.Connection.FrameAlgebra
