import Curvature.Connection.Equations.Evaluate
import Curvature.Connection.Equations.Product

/-!
# The vacuum Yang--Mills equation

Lemma `st:connection:YM-lemma`. The external derivative of a matrix-valued
form differentiates its values on vector fields and corrects each argument
with the Levi-Civita connection. The product rule for the curvature on the
frame identifies the covariant derivative of the curvature with the external
derivative and a commutator. The signed trace is the contracted differential
Bianchi identity of a Ricci flat metric.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) {X Y Z : ∀ p : M, TangentSpace I p}

/-- The external derivative of a matrix-valued one-form, evaluated on fields. -/
def covOne (η : ∀ p : M, TangentSpace I p →ₗ[ℝ] Mat) (X Y : ∀ p : M, TangentSpace I p)
    (p : M) : Mat :=
  matrix (D I X) (fun q => η q (Y q)) p - η p (C.metric.vectorDerivative Y p (X p))

/-- The external derivative of a matrix-valued two-form, evaluated on fields. -/
def covTwo (W : ∀ p : M, TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] Mat)
    (X Y Z : ∀ p : M, TangentSpace I p) (p : M) : Mat :=
  matrix (D I X) (fun q => W q (Y q) (Z q)) p -
    W p (C.metric.vectorDerivative Y p (X p)) (Z p) -
    W p (Y p) (C.metric.vectorDerivative Z p (X p))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- One real entry of a matrix-valued two-form. -/
def slotTwo (W : ∀ p : M, TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] Mat) (u v : Fin 4)
    (p : M) : LinearMap.BilinForm ℝ (TangentSpace I p) :=
  (W p).compr₂ (Matrix.entryLinearMap ℝ ℝ u v)

/-- The external divergence of a matrix-valued two-form, entry by entry. -/
def divTwoMatrix (W : ∀ p : M, TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] Mat) (ν : Fin 4)
    (p : M) : Mat := Matrix.of fun u v => C.divTwo (slotTwo W u v) ν p

/-- The external divergence is the signed frame trace of the derivative. -/
theorem divTwoMatrix_eq (W : ∀ p : M, TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] Mat)
    (hW : ∀ i j u v, SmoothScalar I fun q => W q (C.e i q) (C.e j q) u v) (ν : Fin 4) (p : M) :
    C.divTwoMatrix W ν p = ∑ μ, sign μ • C.covTwo W (C.e μ) (C.e μ) (C.e ν) p := by
  ext u v
  rw [divTwoMatrix, Matrix.of_apply, C.divTwo_eq (slotTwo W u v) (fun i j => hW i j u v),
    Matrix.sum_apply]
  rfl

theorem divMatrix_eq (η : ∀ p : M, TangentSpace I p →ₗ[ℝ] Mat)
    (hη : ∀ i u v, SmoothScalar I fun q => η q (C.e i q) u v) (p : M) :
    C.divMatrix η p = ∑ μ, sign μ • C.covOne η (C.e μ) (C.e μ) p := by
  ext u v
  rw [divMatrix, Matrix.of_apply, C.divOne_eq (slot η u v) (fun i => hη i u v), Matrix.sum_apply]
  rfl

/-- Frame components of the covariant derivative of the curvature. -/
theorem curvature_component (hY : SmoothField I Y) (hZ : SmoothField I Z) (p : M) (α β : Fin 4) :
    (C.frame p).repr (C.metric.mixedDerivative p (X p) (Y p) (Z p) (C.e β p)) α =
      (C.covTwo C.Fform X Y Z p + comm (C.Aform p (X p)) (C.Fform p (Y p) (Z p))) α β := by
  have hg := C.metric.toSmoothMetric
  have hm := mixed_product (Z := C.e β) hg C.atlas hY hZ (C.smooth β) p (X p)
  have hc := C.derivative_component (mixed_smooth (Z := C.e β) hg C.atlas hY hZ (C.smooth β))
    p (X p) α
  have hl : (C.frame p).repr (hg.mixed p (Y p) (Z p) (hg.vectorDerivative (C.e β) p (X p))) α =
      ∑ l, C.Fform p (Y p) (Z p) α l * C.Aform p (X p) l β := by
    rw [C.derivative_frame]
    simp only [SmoothMetric.mixed, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [hm] at hc
  simp only [map_add, Finsupp.add_apply, hl] at hc
  simp only [covTwo, comm, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
  change _ + C.Fform p (hg.vectorDerivative Y p (X p)) (Z p) α β +
    C.Fform p (Y p) (hg.vectorDerivative Z p (X p)) α β + _ =
    D I X (fun q => C.Fform q (Y q) (Z q) α β) p +
      ∑ l, C.Aform p (X p) α l * C.Fform p (Y p) (Z p) l β at hc
  change _ = D I X (fun q => C.Fform q (Y q) (Z q) α β) p - _ - _ + _
  linarith

/-- The covariant derivative of the curvature acting on a frame field. -/
theorem curvature_derivative (hY : SmoothField I Y) (hZ : SmoothField I Z) (p : M) (β : Fin 4) :
    C.metric.mixedDerivative p (X p) (Y p) (Z p) (C.e β p) =
      ∑ α, (C.covTwo C.Fform X Y Z p + comm (C.Aform p (X p)) (C.Fform p (Y p) (Z p))) α β •
        C.e α p := by
  rw [← (C.frame p).sum_repr (C.metric.mixedDerivative p (X p) (Y p) (Z p) (C.e β p))]
  exact Finset.sum_congr rfl fun α _ => by rw [C.curvature_component hY hZ]; rfl

theorem gram_inverse (p : M) :
    (Matrix.of fun i j => g p (C.frame p i) (C.frame p j))⁻¹ = Matrix.diagonal sign := by
  have hd : (Matrix.of fun i j => g p (C.frame p i) (C.frame p j)) = Matrix.diagonal sign :=
    Matrix.ext fun i j => (C.gram p i j).trans (Matrix.diagonal_apply ..).symm
  rw [hd]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  simp only [sign_mul, Matrix.diagonal_one]

/-- The signed trace of the derivative of the curvature of a Ricci flat metric. -/
theorem vacuum_trace (hv : C.metric.Vacuum) (ν α β : Fin 4) (p : M) :
    ∑ μ, sign μ * (C.frame p).repr
      (C.metric.mixedDerivative p (C.e μ p) (C.e μ p) (C.e ν p) (C.e β p)) α = 0 := by
  have h := C.metric.vacuum_divergence C.atlas isOpen_univ
    (C.metric.vacuumOn_univ.mpr hv) (mem_univ p) (C.frame p) (C.e ν p) (C.e α p) (C.e β p)
  have hq : (Matrix.of fun i j => g p (C.frame p i) (C.frame p j))⁻¹ = Matrix.diagonal sign :=
    C.gram_inverse p
  dsimp only at h
  rw [hq] at h
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, C.metric.lower_mixedDerivative] at h
  simp only [C.coord, mul_left_comm _ (sign α), ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ h

theorem raised_comm (μ : Fin 4) (U : Mat) (p : M) :
    comm (C.raisedA μ p) U = sign μ • comm (C.A μ p) U := by
  rw [raisedA, comm, comm, smul_sub, Matrix.smul_mul, Matrix.mul_smul]

/-- The vacuum Yang--Mills equation in the adapted frame. -/
theorem yang_mills (hv : C.metric.Vacuum) (ν : Fin 4) (p : M) :
    C.divTwoMatrix C.Fform ν p + ∑ μ, comm (C.raisedA μ p) (C.F μ ν p) = 0 := by
  have hs : C.divTwoMatrix C.Fform ν p + ∑ μ, comm (C.raisedA μ p) (C.F μ ν p) =
      ∑ μ, sign μ • (C.covTwo C.Fform (C.e μ) (C.e μ) (C.e ν) p +
        comm (C.Aform p (C.e μ p)) (C.Fform p (C.e μ p) (C.e ν p))) := by
    rw [C.divTwoMatrix_eq C.Fform C.smooth_F, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [C.raised_comm, smul_add]; rfl
  rw [hs]
  refine Matrix.ext fun α β => ?_
  rw [Matrix.sum_apply]
  refine (Finset.sum_congr rfl fun μ _ => ?_).trans (C.vacuum_trace hv ν α β p)
  exact congrArg (sign μ * ·) (C.curvature_component (X := C.e μ) (Y := C.e μ) (Z := C.e ν)
    (C.smooth μ) (C.smooth ν) p α β).symm

end Curvature.Connection.Setting
