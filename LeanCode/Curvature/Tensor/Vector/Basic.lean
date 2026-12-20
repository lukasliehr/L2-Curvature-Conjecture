import Curvature.Geometry.OpenConnection
import Curvature.Geometry.MetricDefinitions.Pairing
import Curvature.Tensor.Field
import Curvature.Tensor.OneForm

/-!
# Vectors as tensors with a single upper slot

Part 2, Definitions 10.11 and 10.22 (`st:geometry:tensors-def`,
`st:geometry:tensor-derivative`). The equivalence on fibres uses no basis.
A choice of basis is introduced only to compute a component or a trace.
-/

open Filter Module Set TensorProduct PiTensorProduct
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.Tensor

/-- Collapse the singleton upper group and the empty lower group. -/
def vectorEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] : Tensor V 1 0 ≃ₗ[ℝ] V :=
  TensorProduct.congr (PiTensorProduct.subsingletonEquiv (0 : Fin 1))
    (PiTensorProduct.isEmptyEquiv (Fin 0)) ≪≫ₗ TensorProduct.rid ℝ V

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

@[simp] theorem vectorEquiv_elementary (v : Fin 1 → V) (w : Fin 0 → Dual ℝ V) :
    vectorEquiv V (elementary v w) = v 0 := by simp [vectorEquiv, elementary]

theorem vectorEquiv_symm (v : V) :
    (vectorEquiv V).symm v = elementary (fun _ ↦ v) Fin.elim0 := by
  apply (vectorEquiv V).injective
  simp

@[simp] theorem evaluate_vector (v : V) (u : Fin 1 → Dual ℝ V) (w : Fin 0 → V) :
    evaluate u w ((vectorEquiv V).symm v) = u 0 v := by
  rw [vectorEquiv_symm]
  simp

theorem metricPair_vector (L : V ≃ₗ[ℝ] Dual ℝ V) (v w : V) :
    metricPair L 1 0 ((vectorEquiv V).symm v) ((vectorEquiv V).symm w) = L v w := by
  simp [vectorEquiv_symm, metricPair_elementary]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem vector_components (b : Basis ι ℝ V) (v : V) (i : Fin 1 → ι) (j : Fin 0 → ι) :
    components b 1 0 ((vectorEquiv V).symm v) (i,j) = b.dualBasis (i 0) v := by
  rw [components_eq_evaluate, evaluate_vector]
  rfl

/-- Contracting an endomorphism tensor is the trace of the linear map
obtained by evaluating its only lower slot. -/
theorem vector_contraction_trace (b : Basis ι ℝ V) (t : Tensor V 1 1)
    (L : V →ₗ[ℝ] V) (he : ∀ v, insert 0 v t = (vectorEquiv V).symm (L v)) :
    scalarEquiv V (contract 0 0 t) = LinearMap.trace ℝ V L := by
  rw [← scalar_component b _ Fin.elim0 Fin.elim0, contract_components, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fin.insertNth_zero']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← insert_basis, he, vector_components]
  simp

section Fields

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

/-- Pointwise fibre identification, preserving the underlying section. -/
def vectorFieldEquiv (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    Field E M 1 0 ≃ₗ[ℝ] TangentField E M :=
  LinearEquiv.piCongrRight fun p ↦ vectorEquiv (TangentSpace 𝓘(ℝ, E) p)

def ofVector (X : TangentField E M) : Field E M 1 0 := (vectorFieldEquiv E M).symm X

theorem ofVector_apply (X : TangentField E M) (p : M) :
    ofVector X p = (vectorEquiv _).symm (X p) := rfl

@[simp] theorem ofVector_vectorFieldEquiv (F : Field E M 1 0) :
    ofVector (vectorFieldEquiv E M F) = F := (vectorFieldEquiv E M).symm_apply_apply F

@[simp] theorem vectorFieldEquiv_ofVector (X : TangentField E M) :
    vectorFieldEquiv E M (ofVector X) = X := (vectorFieldEquiv E M).apply_symm_apply X

end Fields

end Curvature.Tensor
