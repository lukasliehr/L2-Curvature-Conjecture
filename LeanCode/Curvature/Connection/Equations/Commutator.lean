import Curvature.Connection.Equations.PotentialEquation
import Curvature.Connection.Classes.Quadratic
import Curvature.Connection.Classes.Setting

/-!
# The commutator of the wave operator with a frame derivative

Lemma `st:connection:commutator`. The exact differential of a function is a
one-form, so its scalarization gives the commutator with every smooth field.
For a spatial frame field the second-order part has the connection
coefficients as factors and the first-order coefficient contains `-T A₀` and
quadratic terms.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) {X : ∀ p : M, TangentSpace I p} {f : M → ℝ}

/-- The commutator of the wave operator with a smooth vector field. -/
theorem box_field (hv : C.metric.Vacuum) (hf : SmoothScalar I f) (hX : SmoothField I X) (p : M) :
    C.box (D I X f) p = D I X (C.box f) p +
      2 * ∑ μ : Fin 4, sign μ * hessian C.metric.toSmoothMetric f p (C.e μ p)
        (C.metric.vectorDerivative X p (C.e μ p)) +
      mvfderiv I f p (C.boxField X p) := by
  have h := C.box_pairing (η := fun q => (mvfderiv I f q).toLinearMap)
    (fun i => hf.directional (C.smooth i)) hX p
  rw [C.boxOne_differential hv hf] at h
  refine h.trans ?_
  have hs (μ : Fin 4) : C.covReal (fun q => (mvfderiv I f q).toLinearMap) (C.e μ)
      (fun q => C.metric.vectorDerivative X q (C.e μ q)) p =
        hessian C.metric.toSmoothMetric f p (C.e μ p)
          (C.metric.vectorDerivative X p (C.e μ p)) :=
    (hessian_apply C.metric.toSmoothMetric hf
      (Y := fun q => C.metric.vectorDerivative X q (C.e μ q))
      (C.metric.smooth_vectorDerivative C.atlas (Z := C.e μ) (C.smooth μ) hX) p (C.e μ p)).symm
  simp only [hs]
  rfl

/-- The commutator with a spatial frame derivative. -/
theorem box_frame (hv : C.metric.Vacuum) (hf : SmoothScalar I f) (i : Fin 3) (p : M) :
    operatorComm C.box (fun h q => C.d h q i) f p =
      2 * ∑ μ, ∑ l, C.raisedA μ p l i.succ * D I (C.e μ) (D I (C.e l) f) p +
      ∑ l, (C.Q p - C.squareA p) l i.succ * D I (C.e l) f p := by
  have h := congrArg (ev I p) ((C.algebra_vacuum hv).box_derivative i.succ ⟨f, hf⟩)
  have hc (l : Fin 4) : ev I p (C.algebra.Q l i.succ - C.algebra.square l i.succ) =
      (C.Q p - C.squareA p) l i.succ := by
    rw [← C.evm_Q, ← C.evm_square]
    rfl
  have hb : (C.algebra.box (⟨f, hf⟩ : smoothAlgebra I M)).1 = C.box f :=
    funext fun q => C.ev_box q _
  simp only [map_add, map_mul, map_sum, map_smul, map_ofNat, C.ev_box, C.ev_D, hc, hb] at h
  rw [operatorComm, sub_eq_iff_eq_add']
  refine h.trans ?_
  simp only [raisedA, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, add_assoc]
  rfl

/-- The second-order part of the commutator. -/
theorem box_frame_second (hf : SmoothScalar I f) (i : Fin 3) (p : M) :
    2 * ∑ μ, ∑ l, C.raisedA μ p l i.succ * D I (C.e μ) (D I (C.e l) f) p =
      2 * ∑ l, ∑ m, C.r l p m i * C.d (fun q => C.d f q m) p l -
      2 * ∑ l, C.k l i p * C.d (C.T f) p l -
      2 * ∑ m, C.q p m i * C.T (fun q => C.d f q m) p - 2 * C.a i p * C.T (C.T f) p := by
  have h := congrArg (ev I p) (C.algebra.second_part i (⟨f, hf⟩ : smoothAlgebra I M))
  simp only [map_sub, map_mul, map_sum, map_smul, C.ev_D, C.ev_T, C.ev_d, C.ev_a, C.ev_k, C.ev_r,
    C.ev_q] at h
  simp only [raisedA, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_sub]
  exact congrArg (2 * ·) h

/-- The first-order coefficient of the commutator. -/
theorem box_frame_first (p : M) :
    C.Q p - C.squareA p = -matrix C.T C.temporalA p + C.Pi p - C.squareA p := by
  rw [C.Q_eq]
  rfl

theorem algebra_coulomb (hc : C.Coulomb) : C.algebra.Coulomb := fun i j => ev_ext fun p => by
  rw [map_zero]
  refine (congrArg (fun U : Mat => U i.succ j.succ) (C.evm_S (p := p))).trans ?_
  exact congrArg (fun U : Rotation => U i j) (hc p)

/-- The contraction of the connection with itself is quadratic with real coefficients. -/
theorem squareA_quadratic (u v : Fin 4) :
    (fun p => C.squareA p u v) ∈ C.cls ℝ (Family.conn * Family.conn) := by
  have h := C.cls_real (C.algebra.square_mem ℝ u v)
  have he : (C.algebra.square u v).1 = fun p => C.squareA p u v :=
    funext fun p => congrArg (fun U : Mat => U u v) (C.evm_square (p := p))
  rwa [he] at h

/-- In a vacuum Coulomb frame the other quadratic part has real coefficients as well. -/
theorem Pi_quadratic (hv : C.metric.Vacuum) (hc : C.Coulomb) (u v : Fin 4) :
    (fun p => C.Pi p u v) ∈ C.cls ℝ (Family.conn * Family.conn) := by
  have h := C.cls_real
    (FrameAlgebra.P_mem ℝ (C.algebra_coulomb hc) (C.algebra_vacuum hv).momentum u v)
  have he : (C.algebra.P u v).1 = fun p => C.Pi p u v :=
    funext fun p => congrArg (fun U : Mat => U u v) (C.evm_P (p := p))
  rwa [he] at h

end Curvature.Connection.Setting
