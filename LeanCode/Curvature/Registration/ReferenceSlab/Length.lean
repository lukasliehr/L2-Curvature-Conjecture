import Curvature.Geometry.Clock
import Curvature.Geometry.ObserverTensor
import Curvature.LinearAlgebra.Diagonal

/-!
# The spacetime extension of the second form

For `st:fm034-2:matched-data`, `st:global-maximal:reference` and
`st:fm188-1:signed-reference`, project both slots onto the slices
before differentiating.
-/

open Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] {g : BilinearField I M}
    (h : IsLorentzian I g) (t : M → ℝ)

def spatialProjection (g : BilinearField I M) (t : M → ℝ) (p : M)
    (u : TangentSpace I p) : TangentSpace I p :=
  u + g p u (normal I g t p) • normal I g t p

def extendedSecond (p : M) (u v : TangentSpace I p) : ℝ :=
  h.secondForm t p (spatialProjection I g t p u) (spatialProjection I g t p v)

theorem extendedSecond_normal (p : M) (hp : clockSquare I g t p < 0)
    (u : TangentSpace I p) :
    extendedSecond I h t p (normal I g t p) u = 0 ∧
    extendedSecond I h t p u (normal I g t p) = 0 := by
  have he : spatialProjection I g t p (normal I g t p) = 0 := by
    simp [spatialProjection,normal_unit hp]
  simp [extendedSecond,he,SmoothMetric.secondForm]

theorem extendedSecond_spatial (p : M) (u v : TangentSpace I p)
    (hu : g p u (normal I g t p) = 0) (hv : g p v (normal I g t p) = 0) :
    extendedSecond I h t p u v = h.secondForm t p u v := by
  simp [extendedSecond,spatialProjection,hu,hv]

end Curvature.Registration
