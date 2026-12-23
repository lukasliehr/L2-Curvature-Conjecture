import Curvature.Connection.Classes.Calculus
import Curvature.Connection.Curl.SecondTerm
import Curvature.Connection.Equations.Commutator
import Curvature.Connection.Equations.Temporals

/-!
# The wave equation for the spatial connection

Proposition `st:connection:Ai`. In vacuum the potential equation with the index `i` contains
`Q = -TA₀ + Π` and the expanded current. Splitting the traces into their temporal and spatial terms
leaves the three principal terms and the matrix `𝒯_i`. In a Coulomb frame `Π` is quadratic, so each
entry of `𝒯_i` is a real combination of the products
`𝓐₀(T𝓐, d𝓐₀) + 𝓐 d𝓐₀ + 𝓑 T𝓐₀ + 𝓑³`.
-/

open Filter Matrix Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

namespace FrameAlgebra

open Family

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The matrix `𝒯_i` in the wave equation for `A_i`. -/
def waveRemainder (i : Fin 3) : Mat₄ B :=
  -((2 : ℝ) • (E.a i • matD E.T (E.A 0))) -
      (2 : ℝ) • ∑ m : Fin 3, E.q m i • matD E.T (E.A m.succ) -
      (2 : ℝ) • ∑ j : Fin 3, E.k j i • matD (E.d j) (E.A 0) +
      ⁅matD E.T (E.A 0), E.A i.succ⁆ + (2 : ℝ) • ⁅E.A 0, matD E.T (E.A i.succ)⁆ -
      ⁅E.A 0, matD (E.d i) (E.A 0)⁆ - ∑ l, matD E.T (E.A 0) l i.succ • E.A l -
      ⁅E.P, E.A i.succ⁆ + ∑ l, E.P l i.succ • E.A l - ∑ l, E.square l i.succ • E.A l +
    E.cubic i.succ

/-- The first-order part of the potential equation with a spatial value index. -/
theorem first_part_space (i : Fin 3) (w : Fin 4 → B) :
    ∑ μ, sign μ • ∑ l, E.A μ l i.succ * E.D μ (w l) =
      -(E.a i * E.T (w 0)) - ∑ m : Fin 3, E.q m i * E.T (w m.succ) -
        ∑ j : Fin 3, E.k j i * E.d j (w 0) +
        ∑ j : Fin 3, ∑ l : Fin 3, E.r j l i * E.d j (w l.succ) := by
  have h (j : Fin 3) : E.A j.succ 0 i.succ = -E.k j i := E.entry_k' j i
  have h₀ : E.A 0 0 i.succ = E.a i := E.entry_0i i
  simp only [Fin.sum_univ_succ (n := 3), sign_zero, sign_succ, one_smul, neg_smul, h, h₀, neg_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  change -(E.a i * E.T (w 0) + ∑ m : Fin 3, E.q m i * E.T (w m.succ)) +
    (-∑ j : Fin 3, E.k j i * E.d j (w 0) +
      ∑ j : Fin 3, ∑ l : Fin 3, E.r j l i * E.d j (w l.succ)) = _
  ring

/-- The spatial current with its traces split. -/
theorem J_space (i : Fin 3) : E.J i.succ = ⁅matD E.T (E.A 0), E.A i.succ⁆ - ⁅E.P, E.A i.succ⁆ +
    (2 : ℝ) • ⁅E.A 0, matD E.T (E.A i.succ)⁆ -
    (2 : ℝ) • ∑ j : Fin 3, ⁅E.A j.succ, matD (E.d j) (E.A i.succ)⁆ -
    ⁅E.A 0, matD (E.d i) (E.A 0)⁆ +
    ∑ j : Fin 3, ⁅E.A j.succ, matD (E.d i) (E.A j.succ)⁆ + E.cubic i.succ := by
  have hq : ⁅E.Q, E.A i.succ⁆ = -⁅matD E.T (E.A 0), E.A i.succ⁆ + ⁅E.P, E.A i.succ⁆ := by
    rw [Q, Bracket.add_left, Bracket.neg_left]
  rw [E.J_expansion, hq, signed_split, signed_split]
  change -(-⁅matD E.T (E.A 0), E.A i.succ⁆ + _) -
    (2 : ℝ) • (-⁅E.A 0, matD E.T (E.A i.succ)⁆ +
      ∑ j : Fin 3, ⁅E.A j.succ, matD (E.d j) (E.A i.succ)⁆) +
    (-⁅E.A 0, matD (E.d i) (E.A 0)⁆ +
      ∑ j : Fin 3, ⁅E.A j.succ, matD (E.d i) (E.A j.succ)⁆) + _ = _
  module

/-- The wave equation for `A_i` in every entry. -/
theorem Vacuum.box_space {E : FrameAlgebra B} (h : Vacuum E) (i : Fin 3) :
    (Matrix.of fun u v => E.box (E.A i.succ u v)) + matD (E.d i) (matD E.T (E.A 0)) -
        matD (E.d i) E.P =
      -((2 : ℝ) • ∑ j : Fin 3, ⁅E.A j.succ, matD (E.d j) (E.A i.succ)⁆) +
        ∑ j : Fin 3, ⁅E.A j.succ, matD (E.d i) (E.A j.succ)⁆ +
        (2 : ℝ) • ∑ j : Fin 3, ∑ l : Fin 3, E.r j l i • matD (E.d j) (E.A l.succ) +
        E.waveRemainder i := by
  ext u v
  have hb := h.box_A i.succ u v
  rw [E.first_part_space i fun l => E.A l u v, E.J_space] at hb
  have hQ : E.D i.succ (E.Q u v) = -E.d i (E.T (E.A 0 u v)) + E.d i (E.P u v) := by
    rw [Q, Matrix.add_apply, Matrix.neg_apply, map_add, map_neg]
    rfl
  have hc : ∑ l, (E.Q l i.succ - E.square l i.succ) * E.A l u v =
      -(∑ l, E.T (E.A 0 l i.succ) * E.A l u v) + ∑ l, E.P l i.succ * E.A l u v -
        ∑ l, E.square l i.succ * E.A l u v := by
    simp only [Q, Matrix.add_apply, Matrix.neg_apply, matD_apply, sub_mul, add_mul, neg_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hQ, hc] at hb
  have h2 (x : B) : (2 : ℝ) • x = 2 * x := by rw [Algebra.smul_def, map_ofNat]
  simp only [waveRemainder, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply, matD_apply, Matrix.of_apply, smul_eq_mul, h2] at hb ⊢
  linear_combination hb

/-! ### The class of the remainder -/

/-- The family `𝓐₀(T𝓐, d𝓐₀) + 𝓐 d𝓐₀ + 𝓑 T𝓐₀ + 𝓑³`. -/
abbrev waveFamily : Family :=
  time * (space.T + time.d) + space * time.d + conn * time.T + conn * conn * conn

section Classes

variable {E} {x y : B}

theorem wave_time (hx : x ∈ E.cls ℝ time) (hy : y ∈ E.cls ℝ (space.T + time.d)) :
    x * y ∈ E.cls ℝ waveFamily := mem_left (mem_left (mem_left (mem_mul hx hy)))

theorem wave_space (hx : x ∈ E.cls ℝ space) (hy : y ∈ E.cls ℝ time.d) :
    x * y ∈ E.cls ℝ waveFamily := mem_left (mem_left (mem_right (mem_mul hx hy)))

theorem wave_conn (hx : x ∈ E.cls ℝ conn) (hy : y ∈ E.cls ℝ time.T) :
    x * y ∈ E.cls ℝ waveFamily := mem_left (mem_right (mem_mul hx hy))

theorem wave_cubic (hx : x ∈ E.cls ℝ (conn * conn)) (hy : y ∈ E.cls ℝ conn) :
    x * y ∈ E.cls ℝ waveFamily := mem_right (mem_mul hx hy)

/-- The cubic matrix has entries in the real span of `𝓑³`. -/
theorem cubic_space_mem (ν u v : Fin 4) : E.cubic ν u v ∈ E.cls ℝ waveFamily := by
  have hs {U : Fin 4 → Mat₄ B} (hU : ∀ μ a b, U μ a b ∈ E.cls ℝ (conn * conn)) :
      (∑ μ, sign μ • ⁅E.A μ, U μ⁆) u v ∈ E.cls ℝ waveFamily := by
    rw [Matrix.sum_apply]
    refine Submodule.sum_mem _ fun μ _ => ?_
    rw [Matrix.smul_apply]
    exact Submodule.smul_mem _ _ (lie_in' (E.A_mem ℝ μ) (hU μ)
      (fun x hx y hy => wave_cubic hy hx) u v)
  have hc (μ a b : Fin 4) : (∑ l, E.A ν l μ • E.A l) a b ∈ E.cls ℝ (conn * conn) := by
    rw [Matrix.sum_apply]
    exact Submodule.sum_mem _ fun l _ => mem_mul (E.A_mem ℝ ν l μ) (E.A_mem ℝ l a b)
  have hd (μ a b : Fin 4) : (∑ l, E.A μ l ν • E.A l) a b ∈ E.cls ℝ (conn * conn) := by
    rw [Matrix.sum_apply]
    exact Submodule.sum_mem _ fun l _ => mem_mul (E.A_mem ℝ μ l ν) (E.A_mem ℝ l a b)
  rw [cubic, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hs hd)) (hs hc))
    (hs fun μ => mem_lie (E.A_mem ℝ μ) (E.A_mem ℝ ν))

/-- In a Coulomb frame with zero momentum each entry of `𝒯_i` is a real combination of the
products in the family. -/
theorem waveRemainder_mem (hc : E.Coulomb) (hm : ∀ l, E.momentum l = 0) (i : Fin 3)
    (u v : Fin 4) : E.waveRemainder i u v ∈ E.cls ℝ waveFamily := by
  have hT (a b : Fin 4) : matD E.T (E.A 0) a b ∈ E.cls ℝ time.T := E.T_time_mem ℝ a b
  have h2 {x : B} (hx : x ∈ E.cls ℝ waveFamily) : (2 : ℝ) • x ∈ E.cls ℝ waveFamily :=
    Submodule.smul_mem _ _ hx
  simp only [waveRemainder, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ (h2 ?_)) (h2 ?_)) (h2 ?_))
      ?_) (h2 ?_)) ?_) ?_) ?_) ?_) ?_) (cubic_space_mem i.succ u v)
  · exact wave_conn (mem_right (E.a_mem ℝ i)) (hT u v)
  · exact Submodule.sum_mem _ fun m _ =>
      wave_time (E.q_mem ℝ m i) (mem_left (E.T_space_mem ℝ m u v))
  · exact Submodule.sum_mem _ fun j _ => wave_space (E.k_mem ℝ j i) (E.d_time_mem ℝ j u v)
  · exact lie_in' hT (E.A_mem ℝ i.succ) (fun x hx y hy => wave_conn hy hx) u v
  · exact lie_in (E.time_mem ℝ) (E.T_space_mem ℝ i)
      (fun x hx y hy => wave_time hx (mem_left hy)) u v
  · exact lie_in (E.time_mem ℝ) (E.d_time_mem ℝ i)
      (fun x hx y hy => wave_time hx (mem_right hy)) u v
  · refine Submodule.sum_mem _ fun l _ => ?_
    rw [smul_eq_mul, mul_comm]
    exact wave_conn (E.A_mem ℝ l u v) (hT l i.succ)
  · exact lie_in (P_mem ℝ hc hm) (E.A_mem ℝ i.succ) (fun x hx y hy => wave_cubic hx hy) u v
  · exact Submodule.sum_mem _ fun l _ =>
      wave_cubic (P_mem ℝ hc hm l i.succ) (E.A_mem ℝ l u v)
  · exact Submodule.sum_mem _ fun l _ =>
      wave_cubic (E.square_mem ℝ l i.succ) (E.A_mem ℝ l u v)

end Classes

end FrameAlgebra

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The matrix `𝒯_i` in the wave equation for the spatial connection. Here `T = e_0`. -/
def waveRemainder (i : Fin 3) (p : M) : Mat :=
  -((2 : ℝ) • (C.a i p • C.dMat 0 (C.A 0) p)) -
      (2 : ℝ) • ∑ m : Fin 3, C.q p m i • C.dMat 0 (C.A m.succ) p -
      (2 : ℝ) • ∑ j : Fin 3, C.k j i p • C.dMat j.succ (C.A 0) p +
      comm (C.dMat 0 (C.A 0) p) (C.A i.succ p) +
      (2 : ℝ) • comm (C.A 0 p) (C.dMat 0 (C.A i.succ) p) -
      comm (C.A 0 p) (C.dMat i.succ (C.A 0) p) -
      ∑ l, C.dMat 0 (C.A 0) p l i.succ • C.A l p - comm (C.Pi p) (C.A i.succ p) +
      ∑ l, C.Pi p l i.succ • C.A l p - ∑ l, C.squareA p l i.succ • C.A l p +
    C.cubic i.succ p

theorem evm_waveRemainder (i : Fin 3) (p : M) :
    evm I p (C.algebra.waveRemainder i) = C.waveRemainder i p := by
  have hT (l : Fin 4) : ev I p (matD C.algebra.T (C.algebra.A 0) l i.succ) =
      C.dMat 0 (C.A 0) p l i.succ := rfl
  simp only [FrameAlgebra.waveRemainder, waveRemainder, C.evm_cubic, frame_ev, C.ev_P,
    C.ev_square, hT]
  rfl

theorem waveRemainder_entry (i : Fin 3) (u v : Fin 4) :
    (C.algebra.waveRemainder i u v).1 = fun p => C.waveRemainder i p u v :=
  funext fun p => congrArg (fun U : Mat => U u v) (C.evm_waveRemainder i p)

/-- The matrix `𝒯_i` is smooth. -/
theorem smooth_waveRemainder (i : Fin 3) : SmoothMatrix I (C.waveRemainder i) := fun u v => by
  rw [← C.waveRemainder_entry]
  exact (C.algebra.waveRemainder i u v).2

theorem smooth_Pi_matrix : SmoothMatrix I C.Pi := fun u v => by
  have h : (C.algebra.P u v).1 = fun p => C.Pi p u v := funext fun p => C.ev_P u v p
  rw [← h]
  exact (C.algebra.P u v).2

/-- **Proposition `st:connection:Ai`.** The wave equation for the spatial connection in vacuum. -/
theorem spatial_wave (hv : C.metric.Vacuum) (i : Fin 3) (p : M) :
    matrix C.box (C.A i.succ) p + C.dMat i.succ (C.dMat 0 (C.A 0)) p - C.dMat i.succ C.Pi p =
      -((2 : ℝ) • ∑ j : Fin 3, comm (C.A j.succ p) (C.dMat j.succ (C.A i.succ) p)) +
        ∑ j : Fin 3, comm (C.A j.succ p) (C.dMat i.succ (C.A j.succ) p) +
        (2 : ℝ) • ∑ j : Fin 3, ∑ l : Fin 3, C.r j p l i • C.dMat j.succ (C.A l.succ) p +
        C.waveRemainder i p := by
  have h := congrArg (evm I p) ((C.algebra_vacuum hv).box_space i)
  have hb : evm I p (Matrix.of fun u v => C.algebra.box (C.algebra.A i.succ u v)) =
      matrix C.box (C.A i.succ) p := by
    ext u v
    exact C.ev_box p (C.algebra.A i.succ u v)
  simp only [C.evm_waveRemainder, hb, frame_ev] at h
  exact h

/-- In a Coulomb frame each entry of `𝒯_i` lies in the real span of the stated products. -/
theorem waveRemainder_class (hv : C.metric.Vacuum) (hc : C.Coulomb) (i : Fin 3) (u v : Fin 4) :
    (fun p => C.waveRemainder i p u v) ∈ C.cls ℝ FrameAlgebra.waveFamily := by
  rw [← C.waveRemainder_entry]
  exact C.cls_real (FrameAlgebra.waveRemainder_mem (C.algebra_coulomb hc)
    (C.algebra_vacuum hv).momentum i u v)

end Setting

end Curvature.Connection
