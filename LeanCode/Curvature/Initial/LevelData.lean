import Curvature.Initial.LevelData.Embedded
import Curvature.Initial.LevelData.Operators

/-!
# Regular level geometry

Definition `st:fd062-1:level-data`. The shape operator on the metric
leaf is exactly the restriction of the ambient raised second form.
This supplies its determinant on the two-dimensional tangent space.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)
open Atlas Hypersurface
namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)

variable (s : ℝ)

theorem shape_incl (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ v, D.shape x.val (D.incl s x v) =
      D.incl s x ((D.hypersurface s).shape x v) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro v
  obtain ⟨w, hw⟩ := (D.tangent_iff s x _).mpr (D.shape_tangent x.property.1 (D.incl s x v))
  rw [← hw]
  apply congrArg (D.incl s x)
  apply (D.riemannian s).nondegenerate x
  ext z
  have H := (D.hypersurface s).shape_lower x v z
  rw [D.form_eq] at H
  refine Eq.trans ?_ H.symm
  rw [gamma, D.restrict_apply, hw, D.shape_lower, D.restrict_apply]

def detTheta (x : level U u s) : ℝ :=
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  LinearMap.det ((D.hypersurface s).shape x)

end Data
end Curvature.Initial.LocalLevels
