import Curvature.Heat.Plane.Adjoint
import Curvature.Heat.Plane.Energy

/-!
# The plane and its covariant energy

Definition 22.10 (`st:heat-a:plane`). `Comparable c` stores the metric
in the specified global chart. `BundleData` supplies the smooth real
metric bundle and connection. Its complexification is formed on every
fibre, and the cotangent components are stored in the coordinate coframe.
The energy is defined on the graph completion of the actual compact
smooth sections. See `BundleData.completion` and `BundleData.test_energy`.
-/
