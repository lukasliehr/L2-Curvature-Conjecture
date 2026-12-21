import Curvature.Initial.Structure.Normal
import Curvature.Geometry.Optical.Trace

/-!
# Ambient derivative of the second form

For `st:initial-angular:structure` (c), the derivative slot is first.
Insert the level normal into that slot before regarding the remaining
tensor as an ordinary bilinear form on the ambient tangent space.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)

local notation "I" => 𝓘(ℝ,V)

def normalTheta (p : M) : LinearMap.BilinForm ℝ (TangentSpace I p) :=
  letI := tangent_finite I p
  Optical.bilinear (Tensor.insert 0 (normal g u p)
    (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
      (Tensor.ofFormField D.theta) p))

theorem theta_cov (Z : TangentField V M) (p : M) (v w : TangentSpace I p) :
    Tensor.evaluate Fin.elim0 ![Z p,v,w]
      (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
        (Tensor.ofFormField D.theta) p) =
      Optical.value (Tensor.covAlong (finBasis ℝ V) D.metric.toSmoothMetric Z
        (Tensor.ofFormField D.theta) p) ![v,w] := by
  letI := tangent_finite I p
  rw [Tensor.covAlong,← Tensor.covariantDerivative_insert,Optical.value_insert]
  rfl

theorem normalTheta_cov (p : M) (v w : TangentSpace I p) :
    D.normalTheta p v w =
      Optical.value (Tensor.covAlong (finBasis ℝ V) D.metric.toSmoothMetric (normal g u)
        (Tensor.ofFormField D.theta) p) ![v,w] := by
  letI := tangent_finite I p
  rw [normalTheta,Optical.bilinear_apply,Tensor.covariantDerivative_insert]
  rfl

theorem normalTheta_apply (p : M) (v w : TangentSpace I p) :
    D.normalTheta p v w =
      Tensor.evaluate Fin.elim0 ![normal g u p,v,w]
        (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
          (Tensor.ofFormField D.theta) p) :=
  (D.normalTheta_cov p v w).trans (D.theta_cov _ p v w).symm

end Curvature.Initial.LocalLevels.Data
