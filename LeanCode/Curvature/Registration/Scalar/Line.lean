import Curvature.Registration.Scalar.Flow.Basic
import Curvature.Geometry.Temporal.Along.Curve

/-!
# Intrinsic scalar transport equations along a curve

The equation for the linear map is tested on all vector fields with
smooth coordinates at the point, using the Levi-Civita derivative
along the actual curve. In particular it applies at either closed
endpoint with the derivative in increasing time.

See `sc:registration:scalar-existence`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Scalar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]

def LinearAt (hg : SmoothMetric I g) (p : ℝ → M) (Y : ℝ → Target)
    (L : ∀ r, TangentSpace I (p r) →L[ℝ] Target)
    (B : Target → Target →L[ℝ] Target →L[ℝ] Target) (v : Target) (U : Set ℝ) (s : ℝ) : Prop :=
  ∀ W : ∀ r, TangentSpace I (p r),
    (∀ a, p s ∈ (extChartAt I a).source → ContDiffWithinAt ℝ ∞ (Temporal.alongCoords I a p W) U s) →
    HasDerivWithinAt (fun r => L r (W r))
      (L s (Temporal.alongD hg p W U s) - B (Y s) v (L s (W s))) U s

def LineAt (hg : SmoothMetric I g) (t : M → ℝ) (p : ℝ → M) (Y : ℝ → Target)
    (L : ∀ r, TangentSpace I (p r) →L[ℝ] Target)
    (A : Target → Target) (B : Target → Target →L[ℝ] Target →L[ℝ] Target)
    (U : Set ℝ) (s : ℝ) : Prop :=
  let v := lapse I g t (p s) • A (L s (normal I g t (p s)))
  HasDerivWithinAt Y v U s ∧ LinearAt hg p Y L B v U s

end Curvature.Registration.Scalar
