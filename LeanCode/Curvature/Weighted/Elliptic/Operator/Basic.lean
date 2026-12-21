import Curvature.Weighted.Elliptic.Measure
import Curvature.Weighted.ScalarWeak.Local

/-!
# Scalar Jacobi expression in a single chart

For `st:weighted-elliptic-b:energy`(3), the coefficients and the
derivatives of the unknown are all evaluated in the given chart.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis)
open Harmonic (metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)

namespace Operator
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {u V : M → ℝ} {c d : OpenPartialHomeomorph M X}

def localJ (g : BilinearField I M) (V u : M → ℝ) (c : OpenPartialHomeomorph M X) : X → ℝ :=
  Geometric.operator (target c) (metricMatrix c g) (V ∘ c.symm) (u ∘ c.symm)

theorem chart_metric (hg : IsRiemannian I g) (hc : c ∈ maximalAtlas I ∞ M) :
    Geometric.Metric (target c) (metricMatrix c g) :=
  ⟨Harmonic.smooth_metricMatrix hg hc,(Harmonic.coordinate_metric hg hc).pos⟩

end Operator
end Curvature.Weighted.Elliptic
