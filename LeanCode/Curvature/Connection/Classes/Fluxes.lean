import Curvature.Connection.Classes.CurrentSource
import Curvature.Connection.Equations.LapseValues

/-!
# Fluxes and sources of the differentiated temporal equation

Lemmas `st:fd040-1:momentum`, `st:fd040-1:first-order`,
`st:fd040-1:curvature` and `st:fd040-1:time-commutator` in a frame algebra.
Each normal derivative is the sum of the frame derivatives of a flux and a
source. The displayed products determine the classes. The acceleration
derivative is the only place where the inverse lapse enters.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

open Family

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)
    (K : Type*) [CommRing K] [Algebra K B]

theorem d_mul (i : Fin 3) (x y : B) : E.d i (x * y) = E.d i x * y + x * E.d i y := der_mul _ x y
theorem T_mul (x y : B) : E.T (x * y) = E.T x * y + x * E.T y := der_mul _ x y

/-! ### The momentum matrices -/

/-- The flux in the normal derivative of the divergence of `M`. -/
def fluxM (l : Fin 3) : Mat₄ B := matD E.T (E.M l) + ∑ i, E.R i l • E.M i

/-- The remaining source of the same derivative. -/
def H_M : Mat₄ B := ∑ i, (E.a i - E.β i) • matD E.T (E.M i) -
  ∑ i, (∑ l, E.d l (E.R i l)) • E.M i - ∑ i, E.T (E.β i) • E.M i

theorem T_M_split : matD E.T (E.divM E.M) = ∑ l, matD (E.d l) (E.fluxM l) + E.H_M := by
  have h : ∑ l, matD (E.d l) (∑ i, E.R i l • E.M i) =
      ∑ i, (∑ l, E.d l (E.R i l)) • E.M i + ∑ i, ∑ l, E.R i l • matD (E.d l) (E.M i) := by
    simp only [map_sum, matD_smul, Finset.sum_add_distrib, Finset.sum_smul]
    exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
  rw [E.T_divM, divM, H_M]
  simp only [fluxM, map_add, Finset.sum_add_distrib, h, sub_smul, Finset.sum_sub_distrib]
  abel

theorem M_mem (i : Fin 3) (u v : Fin 4) : E.M i u v ∈ E.cls K (space * space) := by
  rw [M, Matrix.sum_apply]
  exact Submodule.sum_mem _ fun l _ => mem_mul (E.k_mem K i l) (E.space_mem K l u v)

theorem M_quad (i : Fin 3) (u v : Fin 4) : E.M i u v ∈ E.cls K (conn * conn) :=
  mul_le (fun _ hx _ hy => mem_mul (mem_left hx) (mem_left hy)) (E.M_mem K i u v)

theorem T_M_mem (i : Fin 3) (u v : Fin 4) : E.T (E.M i u v) ∈ E.cls K (space * space.T) := by
  rw [M, Matrix.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, T_mul]
  refine Submodule.add_mem _ ?_ (mem_mul (E.k_mem K i l) (E.T_space_mem K l u v))
  rw [mul_comm]
  exact mem_mul (E.space_mem K l u v) (E.T_k_mem K i l)

theorem fluxM_mem (l : Fin 3) (u v : Fin 4) : E.fluxM l u v ∈ E.cls K F₂ := by
  rw [fluxM, Matrix.add_apply, matD_apply, Matrix.sum_apply]
  refine Submodule.add_mem _
    (mul_le (fun _ hx _ hy => F₂_T (mem_left hx) (T_left hy)) (E.T_M_mem K l u v))
    (Submodule.sum_mem _ fun i _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
  exact F₂_cubic (E.M_quad K i u v) (E.R_mem K i l)

theorem H_M_mem (u v : Fin 4) : E.H_M u v ∈ E.cls K F₁ := by
  simp only [H_M, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, matD_apply, smul_eq_mul]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => ?_)
    (Submodule.sum_mem _ fun i _ => ?_)) (Submodule.sum_mem _ fun i _ => ?_)
  · exact mul_mem_of (x := E.a i - E.β i)
      (mul_le fun _ hx _ hy => F₁_quad (E.trace_conn K i) (mem_left hx) (tail_T hy))
      (E.T_M_mem K i u v)
  · rw [mul_comm, Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ => F₁_tail (mem_right (E.M_quad K i u v)) ?_
    rw [R, map_add]
    exact Submodule.add_mem _ (tail_d (E.d_k_mem K l i l)) (tail_time (E.d_time_mem K l _ _))
  · rw [mul_comm]
    exact F₁_tail (mem_right (E.M_quad K i u v)) (tail_T (E.T_β_mem K i))

/-! ### The first-order rotation term -/

/-- The normal derivative of `a_i e_i f` by the product rule. -/
def H_a (f : B) : B := ∑ i, E.T (E.a i) * E.d i f + ∑ i, E.a i * E.d i (E.T f) +
  (∑ i, E.a i ^ 2) * E.T f + ∑ i, ∑ j, E.a i * E.R i j * E.d j f

theorem T_a_d (f : B) : E.T (∑ i, E.a i * E.d i f) = E.H_a f := by
  simp only [map_sum, T_mul, E.time_space, H_a, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, sq, mul_assoc]
  ring

theorem H_a_mem (u v : Fin 4) : E.H_a (E.A 0 u v) ∈ E.cls E.laurent F₁ := by
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sum_mem _ fun i _ => F₁_tail (E.T_a_mem i) (tail_time (E.d_time_mem _ i u v)))
    (Submodule.sum_mem _ fun i _ => F₁_dT (mem_right (E.accel_mem _ i)) (E.dT_time_mem _ i u v)))
    ?_) (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
  · rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [sq, mul_assoc]
    exact F₁_T (mem_right (E.accel_mem _ i)) (E.accel_time _ i) (E.T_time_mem _ u v)
  · rw [mul_assoc]
    exact F₁_quad (E.accel_time _ i) (E.R_mem _ i j) (tail_time (E.d_time_mem _ j u v))

/-! ### The product of the acceleration and the electric curvature -/

/-- The source left by the normal derivative of `a_i F_{0i}`. -/
def H_F : Mat₄ B := ∑ i, E.T (E.a i) • E.F 0 i.succ - ∑ i, ∑ l, E.d l (E.a i) • E.F l.succ i.succ -
  ∑ i, ∑ l, (E.a i * E.β l) • E.F l.succ i.succ -
  ∑ i, ∑ j, ∑ l, (E.a i * E.r j l i) • E.F j.succ l.succ +
  ∑ i, ∑ j, (E.a i * E.a j) • E.F j.succ i.succ +
  ∑ i, ∑ j, (E.a i * (E.q j i - E.k i j)) • E.F 0 j.succ -
  ∑ i, E.a i • ⁅E.A 0, E.F 0 i.succ⁆ + ∑ i, ∑ j : Fin 3, E.a i • ⁅E.A j.succ, E.F j.succ i.succ⁆

/-- The curvature flux. -/
def fluxF (l : Fin 3) : Mat₄ B := ∑ i, E.a i • E.F l.succ i.succ

variable {E} in
theorem Vacuum.T_F_split (h : Vacuum E) : matD E.T (∑ i, E.a i • E.F 0 i.succ) =
    ∑ l, matD (E.d l) (E.fluxF l) + E.H_F := by
  have hd : ∑ l, matD (E.d l) (E.fluxF l) = ∑ i, ∑ l, E.d l (E.a i) • E.F l.succ i.succ +
      ∑ i, ∑ l, E.a i • matD (E.d l) (E.F l.succ i.succ) := by
    simp only [fluxF, map_sum, matD_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
  rw [hd]
  simp only [map_sum, matD_smul, h.T_F, divF, H_F, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  abel

theorem fluxF_mem (l : Fin 3) (u v : Fin 4) : E.fluxF l u v ∈ E.cls K F₂ := by
  rw [fluxF, Matrix.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    F₂_curv (mem_right (E.accel_mem K i)) (E.F_mem K l.succ i.succ u v)

theorem H_F_mem (u v : Fin 4) : E.H_F u v ∈ E.cls E.laurent F₁ := by
  have h2 {x y : B} (hx : x ∈ E.cls E.laurent conn) (i : Fin 3) (hy : y ∈ E.cls E.laurent curv) :
      E.a i * x * y ∈ E.cls E.laurent F₁ := by
    rw [mul_assoc]
    exact F₁_quad (E.accel_time _ i) hx (tail_curv hy)
  have hl (μ : Fin 4) (i : Fin 3) (ν : Fin 4) :
      E.a i * ⁅E.A μ, E.F μ ν⁆ u v ∈ E.cls E.laurent F₁ :=
    mul_mem_of (x := E.a i) (mul_le fun _ hx _ hy => F₁_quad (E.accel_time _ i) hx (tail_curv hy))
      (mem_lie (E.A_mem _ μ) (E.F_mem _ μ ν) u v)
  simp only [H_F, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.sum_mem _ fun i _ => F₁_tail (E.T_a_mem i) (tail_curv (E.F_mem _ _ _ u v)))
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun l _ =>
      F₁_curv (E.d_time_mem _ l i.succ 0) (E.F_mem _ _ _ u v)))
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun l _ =>
      h2 (E.β_conn _ l) i (E.F_mem _ _ _ u v)))
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ =>
      h2 (E.r_conn _ j l i) i (E.F_mem _ _ _ u v)))
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      h2 (E.accel_time _ j) i (E.F_mem _ _ _ u v)))
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      h2 (Submodule.sub_mem _ (E.q_conn _ j i) (E.k_conn _ i j)) i (E.F_mem _ _ _ u v)))
    (Submodule.sum_mem _ fun i _ => hl 0 i i.succ))
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => hl j.succ i i.succ)

/-! ### The commutator with the leaf Laplacian on a temporal entry -/

/-- The flux of the time commutator. -/
def fluxC (f : B) (l : Fin 3) : B := 2 * ∑ j, E.k l j * E.d j f

/-- The source of the time commutator. -/
def H_C (f : B) : B := -(2 * ∑ l, ∑ j, E.β l * E.k l j * E.d j f) +
  2 * ∑ i, E.a i * E.d i (E.T f) + E.kk * E.T f + 2 * ∑ i, ∑ j, E.k i j * E.a i * E.d j f

variable {E} in
/-- Zero momentum turns the Hessian contraction into a divergence. -/
theorem T_lap_split (hm : ∀ l, E.momentum l = 0) (hn : E.lap E.n = E.n * E.kk) (f : B) :
    E.T (E.lap f) - E.lap (E.T f) = ∑ l, E.d l (E.fluxC f l) + E.H_C f := by
  have hs : ∑ i, ∑ j, E.k i j * E.hessLeaf f i j =
      ∑ l, E.d l (∑ j, E.k l j * E.d j f) - ∑ l, ∑ j, E.β l * E.k l j * E.d j f := by
    have h1 : ∑ i, ∑ j, E.k i j * ∑ l, E.r i l j * E.d l f =
        -∑ l, (∑ i, ∑ m, E.r i m l * E.k i m) * E.d l f := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      rw [E.r_skew i l j]
      ring
    have h2 (l : Fin 3) : (∑ i, ∑ m, E.r i m l * E.k i m) * E.d l f =
        ∑ i, E.d i (E.k i l) * E.d l f - ∑ i, E.β i * E.k i l * E.d l f := by
      rw [← sub_eq_zero.mp (hm l), sub_mul, Finset.sum_mul, Finset.sum_mul]
    simp only [hessLeaf, mul_sub, Finset.sum_sub_distrib, h1, h2, map_sum, d_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun l i => E.d i (E.k i l) * E.d l f),
      Finset.sum_comm (f := fun l i => E.β i * E.k i l * E.d l f)]
    ring
  have h2 (l : Fin 3) (x : B) : E.d l (2 * x) = 2 * E.d l x := by
    rw [two_mul, two_mul, map_add]
  rw [T_lap hm hn, hs, H_C]
  simp only [fluxC, h2, ← Finset.mul_sum]
  ring

theorem two_mem {S : Family} {x : B} (hx : x ∈ E.cls K S) : 2 * x ∈ E.cls K S := by
  rw [two_mul]
  exact Submodule.add_mem _ hx hx

theorem fluxC_mem (l : Fin 3) (u v : Fin 4) : E.fluxC (E.A 0 u v) l ∈ E.cls K F₂ :=
  E.two_mem K (Submodule.sum_mem _ fun j _ =>
    F₂_d (mem_left (E.k_mem K l j)) (d_right (E.d_time_mem K j u v)))

theorem H_C_mem (u v : Fin 4) : E.H_C (E.A 0 u v) ∈ E.cls K F₁ := by
  have h2 {x y : B} (hx : x ∈ E.cls K conn) (hy : y ∈ E.cls K conn) (j : Fin 3) :
      x * y * E.d j (E.A 0 u v) ∈ E.cls K F₁ := by
    rw [mul_assoc]
    exact F₁_quad hx hy (tail_time (E.d_time_mem K j u v))
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.neg_mem _ (E.two_mem K (Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun j _ =>
      h2 (E.β_conn K l) (E.k_conn K l j) j)))
    (E.two_mem K (Submodule.sum_mem _ fun i _ =>
      F₁_dT (mem_right (E.accel_mem K i)) (E.dT_time_mem K i u v)))) ?_)
    (E.two_mem K (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      h2 (E.k_conn K i j) (E.accel_time K i) j))
  rw [kk, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [sq, mul_assoc]
  exact F₁_T (mem_left (E.k_mem K i j)) (E.k_conn K i j) (E.T_time_mem K u v)

end Curvature.Connection.FrameAlgebra
