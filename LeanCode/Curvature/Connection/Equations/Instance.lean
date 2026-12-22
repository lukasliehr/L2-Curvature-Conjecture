import Curvature.Connection.Equations.Attr
import Curvature.Connection.Equations.Derivation
import Curvature.Connection.Equations.Conservation
import Curvature.Connection.Identities
import Curvature.Connection.KEvolution

/-!
# The frame algebra of an actual setting

The smooth functions of a setting with its connection matrices satisfy all
relations of `FrameAlgebra`. Evaluation at a point is a homomorphism of real
algebras. Thus an identity in the frame algebra is an identity on the whole
spacetime, including the two time faces.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

section Evaluation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- Evaluation of smooth functions at one point. -/
def ev (I : ModelWithCorners ℝ E H) (p : M) : smoothAlgebra I M →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : M => ℝ) p).comp (smoothAlgebra I M).val

theorem ev_apply (I : ModelWithCorners ℝ E H) (p : M) (f : smoothAlgebra I M) :
    ev I p f = f.1 p := rfl

/-- Smooth functions agree once all their values agree. -/
theorem ev_ext {I : ModelWithCorners ℝ E H} {f h : smoothAlgebra I M}
    (H : ∀ p, ev I p f = ev I p h) : f = h := Subtype.ext (funext H)

/-- Evaluation of a matrix of smooth functions. -/
def evm (I : ModelWithCorners ℝ E H) (p : M) {m n : Type*} :
    Matrix m n (smoothAlgebra I M) →ₗ[ℝ] Matrix m n ℝ := (ev I p).toLinearMap.mapMatrix

theorem evm_apply (I : ModelWithCorners ℝ E H) (p : M) {m n : Type*}
    (U : Matrix m n (smoothAlgebra I M)) (i : m) (j : n) : evm I p U i j = (U i j).1 p := rfl

theorem evm_mul (I : ModelWithCorners ℝ E H) (p : M) {l m n : Type*} [Fintype m]
    (U : Matrix l m (smoothAlgebra I M)) (V : Matrix m n (smoothAlgebra I M)) :
    evm I p (U * V) = evm I p U * evm I p V :=
  Matrix.map_mul (f := (ev I p).toRingHom)

theorem evm_smul (I : ModelWithCorners ℝ E H) (p : M) {m n : Type*} (f : smoothAlgebra I M)
    (U : Matrix m n (smoothAlgebra I M)) : evm I p (f • U) = ev I p f • evm I p U := by
  ext i j
  exact map_mul (ev I p) f (U i j)

theorem evm_lie (I : ModelWithCorners ℝ E H) (p : M) {n : Type*} [Fintype n]
    (U V : Matrix n n (smoothAlgebra I M)) :
    evm I p ⁅U, V⁆ = evm I p U * evm I p V - evm I p V * evm I p U := by
  rw [Ring.lie_def, map_sub, evm_mul, evm_mul]

end Evaluation

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- Entries of the connection as smooth functions. -/
def smoothA (μ : Fin 4) : Matrix (Fin 4) (Fin 4) (smoothAlgebra I M) :=
  Matrix.of fun i j => ⟨fun p => C.A μ p i j, C.smooth_A μ i j⟩

theorem smoothA_apply (μ i j : Fin 4) (p : M) : (C.smoothA μ i j).1 p = C.A μ p i j := rfl

/-- The lapse and its reciprocal as smooth functions. -/
def smoothLapse : (smoothAlgebra I M)ˣ where
  val := ⟨lapse I g t, C.lapse_smooth⟩
  inv := ⟨fun p => (lapse I g t p)⁻¹, C.lapse_smooth.unary (isOpen_ne (x := (0 : ℝ)))
    (fun p => (lapse_pos (C.timelike p)).ne') (contDiffOn_inv ℝ)⟩
  val_inv := Subtype.ext (funext fun p => mul_inv_cancel₀ (lapse_pos (C.timelike p)).ne')
  inv_val := Subtype.ext (funext fun p => inv_mul_cancel₀ (lapse_pos (C.timelike p)).ne')

theorem cartan_smooth (μ ν : Fin 4) (p : M) :
    evm I p (cartanForm (fun μ => derivation (C.smooth μ)) C.smoothA μ ν) = C.F μ ν p := by
  rw [C.cartan_frame, cartanForm, map_add, map_sub, map_sub, map_sum, evm_lie]
  simp only [evm_smul, C.structure_eq]
  rfl

theorem bracket_smooth (μ ν : Fin 4) {f : M → ℝ} (hf : SmoothScalar I f) (p : M) :
    D I (C.e μ) (D I (C.e ν) f) p - D I (C.e ν) (D I (C.e μ) f) p =
      ∑ l, (C.A μ p l ν - C.A ν p l μ) * D I (C.e l) f p := by
  have h : mvfderiv I f p (bracket C.metric.toSmoothMetric (C.e μ) (C.e ν) p) =
      D I (C.e μ) (D I (C.e ν) f) p - D I (C.e ν) (D I (C.e μ) f) p :=
    bracket_action C.metric.toSmoothMetric (C.smooth μ) (C.smooth ν) hf p
  rw [C.bracket_frame, map_sum] at h
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, C.structure_eq]; rfl

/-- The frame algebra of the smooth functions on a setting. -/
def algebra : FrameAlgebra (smoothAlgebra I M) where
  D μ := derivation (C.smooth μ)
  A := C.smoothA
  n := C.smoothLapse
  diag μ := ev_ext fun p => (C.skew_entries p (C.e μ p)).1
  rot μ i j := ev_ext fun p => (C.skew_entries p (C.e μ p)).2.1 i j
  boost μ i := ev_ext fun p => (C.skew_entries p (C.e μ p)).2.2 i
  symm i j := ev_ext fun p => by
    simp only [ev_apply, C.smoothA_apply, (C.spatial_boost _ _ p).2.1, C.k_symm i j]
  maximal := ev_ext fun p => by
    simp only [map_sum, ev_apply, C.smoothA_apply, (C.spatial_boost _ _ p).2.1,
      Finset.sum_neg_distrib, C.trace_zero, neg_zero, map_zero]
  lapse i := ev_ext fun p => by
    rw [map_mul]
    exact (C.d_lapse i p).trans (congrArg (lapse I g t p * ·) (C.temporal_boost i p).2.1.symm)
  bracket μ ν f := ev_ext fun p => by
    simp only [map_sub, map_sum, map_mul]
    exact C.bracket_smooth μ ν f.2 p
  ricci μ ν := ev_ext fun p => by
    have he (μ ν : Fin 4) : ev I p (∑ l, cartanForm (fun μ => derivation (C.smooth μ))
        C.smoothA l μ l ν) = C.metric.ricciValue p (C.e μ p) (C.e ν p) := by
      rw [C.ricci_trace_F, map_sum]
      exact Finset.sum_congr rfl fun l _ => congrArg (fun U : Mat => U l ν)
        (C.cartan_smooth l μ p)
    rw [he, he, C.metric.ricciValue_symm]

end Setting
end Curvature.Connection
