import Curvature.Bel.Region.Shape
import Curvature.Measure.ChartDensity.Induced
import Curvature.Geometry.MetricDefinitions.Core

/-!
# Spacelike input graph for a comparison region

Definition 19.37 (`st:fd021-1:region`). The graph has its own
smooth atlas and may have boundary. Its image has the subspace topology.
The height function used to cut the comparison region need only
describe the points of the initial face.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Bel.Region

local notation "I₄" => 𝓘(ℝ,ChartPoint)

/-- Interpret coordinate coefficients in the ambient chart. -/
def ambientForm (g : ChartPoint → Chart.Form ChartPoint) : BilinearField I₄ ChartPoint :=
  fun p => g p

structure Graph (g : ChartPoint → Chart.Form ChartPoint) (T : ChartPoint → ChartPoint) where
  points : Set ChartPoint
  H : Type
  [topology : TopologicalSpace H]
  I : ModelWithCorners ℝ ChartSpace H
  [charts : ChartedSpace H points]
  [manifold : IsManifold I ∞ points]
  atlas : HasChartExtensions I I (id : points → points)
  smooth : ContMDiff I I₄ ∞ (Subtype.val : points → ChartPoint)
  extension : HasChartExtensions I I₄ (Subtype.val : points → ChartPoint)
  graph : Set.InjOn Prod.snd points
  immersion : ∀ p : points, Function.Injective (mfderiv I I₄ Subtype.val p)
  spacelike : IsRiemannian I (inducedField I I₄ (Subtype.val : points → ChartPoint) (ambientForm g))
  normal : ChartPoint → ChartPoint
  normal_smooth : ContMDiff I I₄ ∞ (points.restrict normal)
  unit : ∀ p ∈ points, g p (normal p) (normal p) = -1
  future : ∀ p ∈ points, g p (normal p) (T p) < 0
  perpendicular : ∀ (p : points) (v : TangentSpace I p),
    g p (normal p) (mfderiv I I₄ Subtype.val p v) = 0

attribute [instance] Graph.topology Graph.charts Graph.manifold

namespace Graph

variable {g : ChartPoint → Chart.Form ChartPoint} {T : ChartPoint → ChartPoint} (G : Graph g T)

def measure : Measure ChartPoint :=
  (G.spacelike.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)).map
    (Subtype.val : G.points → ChartPoint)

end Graph
end Curvature.Bel.Region
