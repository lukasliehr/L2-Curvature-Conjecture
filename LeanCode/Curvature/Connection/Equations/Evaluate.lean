import Curvature.Connection.Equations.Derived
import Curvature.Connection.Equations.Instance
import Curvature.Connection.Equations.Spatial

/-!
# Values of the frame algebra of a setting

At every spacetime point the derived elements of the frame algebra have the
values of the corresponding objects in Definitions `st:connection:setting`
and `st:connection:connection`.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) (p : M)

theorem ev_a (i : Fin 3) : ev I p (C.algebra.a i) = C.a i p := (C.temporal_boost i p).2.1

theorem ev_k (i j : Fin 3) : ev I p (C.algebra.k i j) = C.k i j p := by
  rw [FrameAlgebra.k, map_neg]
  exact neg_eq_iff_eq_neg.mpr (C.spatial_boost i j p).2.1

theorem ev_r (i l j : Fin 3) : ev I p (C.algebra.r i l j) = C.r i p l j := rfl
theorem ev_q (l j : Fin 3) : ev I p (C.algebra.q l j) = C.q p l j := rfl

theorem ev_R (i l : Fin 3) : ev I p (C.algebra.R i l) = C.R i l p := by
  rw [FrameAlgebra.R, map_add, C.ev_k, C.ev_q, R]

theorem ev_β (l : Fin 3) : ev I p (C.algebra.β l) = C.beta l p := by
  rw [FrameAlgebra.β, map_sum]
  rfl

theorem ev_n : ev I p (C.algebra.n : smoothAlgebra I M) = lapse I g t p := rfl

theorem ev_D (μ : Fin 4) (f : smoothAlgebra I M) :
    ev I p (C.algebra.D μ f) = D I (C.e μ) f.1 p := rfl
theorem ev_T (f : smoothAlgebra I M) : ev I p (C.algebra.T f) = C.T f.1 p := rfl
theorem ev_d (i : Fin 3) (f : smoothAlgebra I M) : ev I p (C.algebra.d i f) = C.d f.1 p i := rfl

theorem ev_div (V : Fin 3 → smoothAlgebra I M) :
    ev I p (C.algebra.div V) = C.divSpace (fun i => (V i).1) p := by
  simp only [FrameAlgebra.div, map_sub, map_sum, map_mul, C.ev_d, C.ev_β]
  rfl

theorem ev_lap (f : smoothAlgebra I M) : ev I p (C.algebra.lap f) = C.lap f.1 p := by
  rw [FrameAlgebra.lap, C.ev_div, C.lap_eq_div]
  rfl

theorem ev_box (f : smoothAlgebra I M) : ev I p (C.algebra.box f) = C.box f.1 p := by
  rw [C.box_apply f.2]
  simp only [FrameAlgebra.box, FrameAlgebra.ddiv, FrameAlgebra.dOne, map_sum, map_smul, map_sub,
    map_mul, smul_eq_mul, C.derivative_frame]
  rfl

variable {p}

theorem evm_A (μ : Fin 4) : evm I p (C.algebra.A μ) = C.A μ p := rfl
theorem evm_F (μ ν : Fin 4) : evm I p (C.algebra.F μ ν) = C.F μ ν p := C.cartan_smooth μ ν p

theorem evm_D (μ : Fin 4) (U : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)) :
    evm I p (matD (C.algebra.D μ) U) = matrix (D I (C.e μ)) (fun q => evm I q U) p := rfl
theorem evm_T (U : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)) :
    evm I p (matD C.algebra.T U) = matrix C.T (fun q => evm I q U) p := rfl
theorem evm_d (i : Fin 3) (U : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)) :
    evm I p (matD (C.algebra.d i) U) = matrix (D I (C.e i.succ)) (fun q => evm I q U) p := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem evm_comm (U V : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)) :
    evm I p ⁅U, V⁆ = comm (evm I p U) (evm I p V) := evm_lie I p U V

theorem evm_divM (V : Fin 3 → Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)) :
    evm I p (C.algebra.divM V) = C.divMat (fun i q => evm I q (V i)) p := by
  ext u v
  rw [evm_apply, C.algebra.divM_apply]
  exact C.ev_div p _

theorem evm_lapM (U : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M)) :
    evm I p (C.algebra.lapM U) = matrix C.lap (fun q => evm I q U) p := by
  ext u v
  rw [evm_apply, C.algebra.lapM_apply]
  exact C.ev_lap p _

theorem evm_S : evm I p C.algebra.S = C.S p := by
  rw [FrameAlgebra.S, C.evm_divM]
  ext u v
  rw [S]
  simp only [divMat, divSpace, beta, Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Matrix.of_apply]
  rw [Finset.sum_comm (f := fun i k => C.r i p k i * C.A k.succ p u v)]
  rfl

theorem evm_P : evm I p C.algebra.P = C.Pi p := by
  rw [FrameAlgebra.P, map_add, C.evm_S, map_sum, Pi]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [evm_smul, C.ev_a, C.evm_A]

theorem evm_Q : evm I p C.algebra.Q = C.Q p := by
  rw [FrameAlgebra.Q, map_add, C.evm_P, C.Q_eq, map_neg]
  rfl

theorem evm_square : evm I p C.algebra.square = C.squareA p := by
  rw [FrameAlgebra.square, C.squareA_eq, map_add, map_neg, map_sum, evm_mul]
  simp only [evm_mul, C.evm_A, sq]

theorem evm_M (i : Fin 3) : evm I p (C.algebra.M i) = C.Mentry i p := by
  rw [FrameAlgebra.M, map_sum, Mentry]
  exact Finset.sum_congr rfl fun l _ => by rw [evm_smul, C.ev_k, C.evm_A]

variable (p) in
theorem ev_momentum (l : Fin 3) : ev I p (C.algebra.momentum l) = C.momentumEntry l p := by
  simp only [FrameAlgebra.momentum, momentumEntry, map_sub, map_sum, map_mul, C.ev_β, C.ev_k,
    C.ev_r, C.ev_d]
  have he (i : Fin 3) : (C.algebra.k i l).1 = C.k i l := funext fun q => C.ev_k q i l
  simp only [he]
  rfl

/-- The momentum equation on all leaves is an equation in the frame algebra. -/
theorem algebra_momentum (hm : C.Momentum) (l : Fin 3) : C.algebra.momentum l = 0 :=
  ev_ext fun p => by rw [C.ev_momentum, C.momentum_iff.mp hm, map_zero]

attribute [frame_ev] map_zero map_add map_sub map_neg map_sum map_mul map_smul map_pow
  evm_smul evm_mul
  ev_a ev_k ev_r ev_q ev_R ev_β ev_n ev_D ev_T ev_d ev_div ev_lap ev_box ev_momentum
  evm_A evm_F evm_D evm_T evm_d evm_comm evm_divM evm_lapM evm_S evm_P evm_Q evm_square evm_M

end Curvature.Connection.Setting
