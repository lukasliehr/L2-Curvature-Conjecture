import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Geometry.MetricDefinitions.Slice

/-!
# Metrics, index operations, time orientation and embedded slices

Definition 10.13 (`st:geometry:metric-def`).

* `Core` relates the metric predicates, tangent duality and the smooth
  Riemannian bundle structure.
* `Tensor.Metric` raises and lowers individual slots. `Pairing` constructs
  the full contraction and its fibre norm.
* `Slice` proves openness, inverse smooth transitions and the pullback
  formula using the actual ambient chart differential.
-/
