import Curvature.Registration.ReferenceSlab.Length
import Curvature.Geometry.CapTransport
import Curvature.Tensor.Bilinear

/-!
# Projection of the second form in both ambient slots

For `st:fd034-2:tilted-k`, the spacetime field being differentiated
is the extension by zero in each normal slot.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] {g : BilinearField I M}
    (h : IsLorentzian I g) (t : M → ℝ)

def spatialProjectionLinear (g : BilinearField I M) (p : M) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
  LinearMap.id + ((g p).toBilinForm.flip (normal I g t p)).smulRight (normal I g t p)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem spatialProjectionLinear_apply (g : BilinearField I M) (p : M) (u : TangentSpace I p) :
    spatialProjectionLinear I t g p u = spatialProjection I g t p u := rfl

def extendedSecondLinear (p : M) : LinearMap.BilinForm ℝ (TangentSpace I p) :=
  -((g p).toBilinForm.comp
    ((h.vectorDerivative (normal I g t) p).toLinearMap.comp (spatialProjectionLinear I t g p))
    (spatialProjectionLinear I t g p))

theorem extendedSecondLinear_apply (p : M) (u v : TangentSpace I p) :
    extendedSecondLinear I h t p u v = extendedSecond I h t p u v := rfl

def extendedSecondField : Cap.Ambient I M 0 2 := fun p =>
  letI := tangent_finite I p
  Tensor.ofBilinear (extendedSecondLinear I h t p)

theorem extendedSecondField_value (p : M) (u : Fin 0 → Dual ℝ (TangentSpace I p))
    (v : Fin 2 → TangentSpace I p) :
    Tensor.evaluate u v (extendedSecondField I h t p) = extendedSecond I h t p (v 0) (v 1) :=
  letI := tangent_finite I p
  Tensor.ofBilinear_apply _ u v

end Curvature.Registration
