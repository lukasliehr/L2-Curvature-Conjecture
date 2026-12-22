import Curvature.Connection.Classes.LapseSource

/-!
# The differentiated temporal equations in a frame algebra

The two equations of Proposition `st:connection:TA0` for one frame. The
normal derivative of the equation for the rotational entries and the
commutator with the leaf Laplacian combine the previous splits. The equation
for a spatial derivative of `T n` has the full lapse source as one flux.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

open Family

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The flux in the equation for `T q`. -/
def fluxQ (u v l : Fin 3) : B := E.J l.succ u.succ v.succ - 2 * E.fluxM l u.succ v.succ -
  E.fluxF l u.succ v.succ - E.fluxC (E.q u v) l

/-- The source in the equation for `T q`. -/
def sourceQ (u v : Fin 3) : B := E.H_J u.succ v.succ - 2 * E.H_M u.succ v.succ -
  E.H_F u.succ v.succ + E.T (E.K u.succ v.succ) - 2 * E.H_a (E.q u v) - E.H_C (E.q u v)

variable {E}

theorem Vacuum.lap_T_q (h : Vacuum E) (hc : E.Coulomb) (u v : Fin 3) :
    E.lap (E.T (E.q u v)) = ∑ l, E.d l (E.fluxQ u v l) + E.sourceQ u v := by
  have h2 (δ : Derivation ℝ B B) (x : B) : δ (2 * x) = 2 * δ x := by
    rw [two_mul, two_mul, map_add]
  have hq := congrArg (fun U : Matrix (Fin 4) (Fin 4) B => E.T (U u.succ v.succ)) h.lap_A₀_div
  have hJ := congrArg (fun U : Matrix (Fin 4) (Fin 4) B => U u.succ v.succ) h.T_J_split
  have hM := congrArg (fun U : Matrix (Fin 4) (Fin 4) B => U u.succ v.succ) E.T_M_split
  have hF := congrArg (fun U : Matrix (Fin 4) (Fin 4) B => U u.succ v.succ) h.T_F_split
  have ha := E.T_a_d (E.q u v)
  have hC := T_lap_split h.momentum h.lap_n (E.q u v)
  have hr (x : B) : (2 : ℝ) • x = 2 * x := by rw [Algebra.smul_def, map_ofNat]
  simp only [E.lapM_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, matD_apply,
    hc u v, hr, map_add, map_sub, map_zero, h2, zero_add] at hq
  simp only [Matrix.add_apply, matD_apply, Matrix.sum_apply] at hJ hM hF
  have hd : (∑ i, E.a i • matD (E.d i) (E.A 0)) u.succ v.succ = ∑ i, E.a i * E.d i (E.q u v) := by
    rw [Matrix.sum_apply]
    rfl
  have hf : (∑ i, E.a i • E.F 0 i.succ) u.succ v.succ =
      ∑ i, (E.a i • E.F 0 i.succ) u.succ v.succ := Matrix.sum_apply _ _ _ _
  change E.T (E.lap (E.q u v)) = _ at hq
  rw [hd, ha, hf, hJ, hM, hF] at hq
  simp only [fluxQ, sourceQ, map_sub, h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination hq - hC

theorem fluxQ_mem (h : Vacuum E) (hc : E.Coulomb) (u v l : Fin 3) :
    E.fluxQ u v l ∈ E.cls E.laurent F₂ :=
  Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (J_flux _ hc h.momentum l _ _)
    (E.two_mem _ (E.fluxM_mem _ l _ _))) (E.fluxF_mem _ l _ _)) (E.fluxC_mem _ l _ _)

theorem sourceQ_mem (h : Vacuum E) (hc : E.Coulomb) (u v : Fin 3) :
    E.sourceQ u v ∈ E.cls E.laurent F₁ :=
  Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.sub_mem _ (H_J_mem _ hc h.momentum _ _) (E.two_mem _ (E.H_M_mem _ _ _)))
    (E.H_F_mem _ _)) (T_K_mem _ hc h.momentum _ _)) (E.two_mem _ (E.H_a_mem _ _)))
    (E.H_C_mem _ _ _)

/-- The flux in the equation for a derivative of `T n`. -/
def fluxN (E : FrameAlgebra B) (m l : Fin 3) : B := if l = m then E.lapseSource else 0

theorem Vacuum.lap_d_T_n (h : Vacuum E) (m : Fin 3) : E.lap (E.d m (E.T E.n)) =
    ∑ l, E.d l (E.fluxN m l) + E.H_S (E.T E.n) m := by
  have hs : ∑ l, E.d l (E.fluxN m l) = E.d m E.lapseSource := by
    rw [Finset.sum_eq_single m (fun l _ hl => by rw [fluxN, if_neg hl, map_zero])
      fun hm => absurd (Finset.mem_univ m) hm, fluxN, if_pos rfl]
  rw [hs, ← h.lap_T_n_source, ← E.lap_d]
  ring

theorem fluxN_mem (m l : Fin 3) : E.fluxN m l ∈ E.cls E.laurent F₂ := by
  unfold fluxN
  split_ifs
  exacts [E.lapseSource_mem, Submodule.zero_mem _]

end Curvature.Connection.FrameAlgebra
