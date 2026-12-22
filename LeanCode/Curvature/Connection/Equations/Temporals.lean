import Curvature.Connection.Equations.Components
import Curvature.Connection.Equations.Lapse

/-!
# Temporal equations in a setting

Proposition `st:connection:A0`(a),(b), Lemmas `st:connection:TF-lemma`,
`st:connection:J-spatial` and the identity in Proposition
`st:connection:q-equation`. Each formula is the value at a point of the
corresponding identity in the frame algebra. Rotational parts are spatial
rows and columns, so they commute with all scalar derivatives.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The undifferentiated matrix in the equation for `A₀`. -/
def K₀ (p : M) : Mat := ∑ l, C.Pi p l 0 • C.A l p - ∑ l, C.squareA p l 0 • C.A l p

/-- The undifferentiated matrix in the divergence form of that equation. -/
def Kmat (p : M) : Mat :=
  C.K₀ p + (2 : ℝ) • ∑ i, ∑ m, ∑ l, (C.k i m p * C.r i p m l) • C.A l.succ p -
    ∑ i, C.a i p • (C.a i p • C.A 0 p + ∑ l, C.R i l p • C.A l.succ p) +
    ∑ i, C.a i p • comm (C.A 0 p) (C.A i.succ p)

/-- The leaf divergence of the curvature on its first slot. The second slot
is corrected with the leaf connection and matrix entries are functions. -/
def divCurv (i : Fin 3) (p : M) : Mat :=
  ∑ j, (matrix (D I (C.e j.succ)) (C.F j.succ i.succ) p -
    C.Fform p (C.spatialDerivative p (C.e j.succ p) j) (C.e i.succ p) -
    C.Fform p (C.e j.succ p) (C.spatialDerivative p (C.e j.succ p) i))

/-- The frame formula for the leaf divergence of the curvature. -/
theorem divCurv_eq (i : Fin 3) (p : M) : C.divCurv i p =
    ∑ j : Fin 3, matrix (D I (C.e j.succ)) (C.F j.succ i.succ) p -
      ∑ l, C.beta l p • C.F l.succ i.succ p -
      ∑ j, ∑ l, C.r j p l i • C.F j.succ l.succ p := by
  have h1 : ∑ j : Fin 3, C.Fform p (C.spatialDerivative p (C.e j.succ p) j) (C.e i.succ p) =
      ∑ l, C.beta l p • C.F l.succ i.succ p := by
    simp only [C.spatialDerivative_eq, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, beta, Finset.sum_smul]
    exact Finset.sum_comm
  have h2 (j : Fin 3) : C.Fform p (C.e j.succ p) (C.spatialDerivative p (C.e j.succ p) i) =
      ∑ l, C.r j p l i • C.F j.succ l.succ p := by
    rw [C.spatialDerivative_eq, map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  simp only [divCurv, Finset.sum_sub_distrib, h1, h2]

theorem ev_P (u v : Fin 4) (p : M) : ev I p (C.algebra.P u v) = C.Pi p u v :=
  congrArg (fun U : Mat => U u v) (C.evm_P (p := p))
theorem ev_square (u v : Fin 4) (p : M) : ev I p (C.algebra.square u v) = C.squareA p u v :=
  congrArg (fun U : Mat => U u v) (C.evm_square (p := p))

theorem evm_K₀ (p : M) : evm I p C.algebra.K₀ = C.K₀ p := by
  simp only [FrameAlgebra.K₀, K₀, frame_ev, C.ev_P, C.ev_square]

theorem evm_K (p : M) : evm I p C.algebra.K = C.Kmat p := by
  simp only [FrameAlgebra.K, Kmat, C.evm_K₀, frame_ev]

theorem evm_divF (i : Fin 3) (p : M) : evm I p (C.algebra.divF i) = C.divCurv i p := by
  rw [C.divCurv_eq]
  simp only [FrameAlgebra.divF, frame_ev]

/-- The second form of the undifferentiated matrix. -/
theorem K₀_eq (p : M) : C.K₀ p = ∑ j : Fin 3, C.Pi p j.succ 0 • C.A j.succ p -
    ∑ j : Fin 3, C.squareA p j.succ 0 • C.A j.succ p +
      (C.normSqA p - C.normSqK p) • C.A 0 p := by
  have h := congrArg (evm I p) C.algebra.K₀_eq
  simp only [C.evm_K₀, frame_ev, C.ev_P, C.ev_square] at h
  exact h

/-- The elliptic equation for the temporal connection in vacuum. -/
theorem laplacian_A₀ (hv : C.metric.Vacuum) (p : M) : matrix C.lap (C.A 0) p =
    matrix C.T C.S p + C.Jform p (C.e 0 p) - ∑ i, C.a i p • matrix C.T (C.A i.succ) p -
      (2 : ℝ) • ∑ i, ∑ l, C.k i l p • matrix (D I (C.e i.succ)) (C.A l.succ) p -
      ∑ i, C.a i p • matrix (D I (C.e i.succ)) (C.A 0) p + C.K₀ p := by
  have h := congrArg (evm I p) (C.algebra_vacuum hv).lap_A₀
  simp only [C.evm_K₀, C.evm_J, frame_ev] at h
  rw [C.Jform_frame]
  exact h

/-- The temporal current has no normal derivative of the temporal connection. -/
theorem current_temporal (p : M) : C.Jform p (C.e 0 p) = -comm (C.Pi p) (C.A 0 p) -
    (2 : ℝ) • ∑ j : Fin 3, comm (C.A j.succ p) (matrix (D I (C.e j.succ)) (C.A 0) p) +
    ∑ j : Fin 3, comm (C.A j.succ p) (matrix C.T (C.A j.succ) p) + C.cubic 0 p := by
  have h := congrArg (evm I p) C.algebra.J_zero
  simp only [C.evm_cubic, C.evm_J, frame_ev] at h
  rw [C.Jform_frame]
  exact h

/-- The normal derivative of the electric curvature in vacuum. -/
theorem T_F (hv : C.metric.Vacuum) (i : Fin 3) (p : M) : matrix C.T (C.F 0 i.succ) p =
    C.divCurv i p + ∑ j, C.a j p • C.F j.succ i.succ p +
      ∑ j, (C.q p j i - C.k i j p) • C.F 0 j.succ p - comm (C.A 0 p) (C.F 0 i.succ p) +
      ∑ j : Fin 3, comm (C.A j.succ p) (C.F j.succ i.succ p) := by
  have h := congrArg (evm I p) ((C.algebra_vacuum hv).T_F i)
  simp only [C.evm_divF, frame_ev] at h
  exact h

/-- The spatial components of the current. -/
theorem current_spatial (i : Fin 3) (p : M) : C.Jform p (C.e i.succ p) =
    comm (matrix C.T (C.A 0) p) (C.A i.succ p) - comm (C.Pi p) (C.A i.succ p) +
      comm (C.A 0 p) (matrix C.T (C.A i.succ) p) -
      comm (C.A 0 p) (∑ l, C.A 0 p l i.succ • C.A l p) -
      ∑ j : Fin 3, comm (C.A j.succ p) (matrix (D I (C.e j.succ)) (C.A i.succ) p) +
      ∑ j : Fin 3, comm (C.A j.succ p) (∑ l, C.A j.succ p l i.succ • C.A l p) +
      comm (C.A 0 p) (C.F 0 i.succ p) -
      ∑ j : Fin 3, comm (C.A j.succ p) (C.F j.succ i.succ p) := by
  have h := congrArg (evm I p) (C.algebra.J_succ i)
  simp only [C.evm_J, frame_ev] at h
  rw [C.Jform_frame]
  exact h

/-- The second form of the matrix in the divergence equation. -/
theorem Kmat_eq (p : M) : C.Kmat p = ∑ j : Fin 3, C.Pi p j.succ 0 • C.A j.succ p -
    ∑ j : Fin 3, C.squareA p j.succ 0 • C.A j.succ p - C.normSqK p • C.A 0 p +
    (2 : ℝ) • ∑ i, ∑ m, ∑ l, (C.k i m p * C.r i p m l) • C.A l.succ p -
    ∑ i, C.a i p • ∑ l, C.R i l p • C.A l.succ p +
    ∑ i, C.a i p • comm (C.A 0 p) (C.A i.succ p) := by
  have h := congrArg (evm I p) C.algebra.K_eq
  simp only [C.evm_K, frame_ev, C.ev_P, C.ev_square] at h
  exact h

/-- The divergence form of the equation for the full temporal matrix. -/
theorem laplacian_A₀_div (hv : C.metric.Vacuum) (p : M) : matrix C.lap (C.A 0) p =
    matrix C.T C.S p + C.Jform p (C.e 0 p) - (2 : ℝ) • C.divMat C.Mentry p -
      (2 : ℝ) • ∑ i, C.a i p • matrix (D I (C.e i.succ)) (C.A 0) p -
      ∑ i, C.a i p • C.F 0 i.succ p + C.Kmat p := by
  have h := congrArg (evm I p) (C.algebra_vacuum hv).lap_A₀_div
  simp only [C.evm_K, C.evm_J, frame_ev] at h
  rw [C.Jform_frame]
  exact h

/-- The equation for the rotational part of the temporal connection. -/
theorem laplacian_q (hv : C.metric.Vacuum) (hc : C.Coulomb) (p : M) :
    (Matrix.of fun i j => C.lap (fun r => C.q r i j) p : Rotation) =
      rot (C.Jform p (C.e 0 p)) - (2 : ℝ) • rot (C.divMat C.Mentry p) -
        (2 : ℝ) • ∑ l, C.a l p • Matrix.of (fun i j => C.d (fun r => C.q r i j) p l) -
        ∑ l, C.a l p • rot (C.F 0 l.succ p) + rot (C.Kmat p) := by
  ext i j
  have h := congrArg (fun U : Mat => U i.succ j.succ) (C.laplacian_A₀_div hv p)
  have hs : (fun r => C.S r i.succ j.succ) = fun _ => 0 :=
    funext fun r => congrArg (fun U : Rotation => U i j) (hc r)
  have hz : matrix C.T C.S p i.succ j.succ = 0 := by
    change mvfderiv I (fun r => C.S r i.succ j.succ) p _ = 0
    rw [hs, mvfderiv_const, zero_apply]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, hz,
    zero_add] at h ⊢
  exact h

end Curvature.Connection.Setting
