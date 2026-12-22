import Curvature.Dispersive.Phase.Angular
import Curvature.Optical.AngularGeometry.Derived

/-!
# The angles in the unit sphere

For `st:fm114-1:geometry`. The angles form the unit sphere of `ℝ³` and a direction at `ω` is a
vector of the plane `ω^⊥`, with the Euclidean length. The derivative `d_ω` in such a direction is
the derivative of the calculus on a general manifold of angles.
-/

open Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Angular (Sphere Space ChartPlane planeAt identifyPlane)

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth phase on `J × Σ × 𝕊²` with `Tu = |∇u| > 0`. -/
abbrev SpherePhase (D : NormalSlab J E M) := PositivePhase D ChartPlane (univ : Set Sphere)

/-- A vector of the plane `ω^⊥` as a tangent vector of the sphere. -/
def direction (z : Sphere) (ϑ : planeAt z) : TangentSpace 𝓘(ℝ,ChartPlane) z :=
  (identifyPlane z).symm ϑ

/-- The derivative `d_ω f` in the direction of a vector of `ω^⊥`. -/
theorem angular_direction (f : Sphere → F) (z : Sphere) (ϑ : planeAt z) :
    angular ChartPlane f z (direction z ϑ) = Dispersive.angularD f z ϑ := by
  have h := Dispersive.angularD_apply f z (direction z ϑ)
  rw [direction,LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Every tangent vector of the sphere is a vector of `ω^⊥`. -/
theorem direction_surjective (z : Sphere) : Function.Surjective (direction z) :=
  (identifyPlane z).symm.surjective

end Curvature.Optical.AngularGeometry
