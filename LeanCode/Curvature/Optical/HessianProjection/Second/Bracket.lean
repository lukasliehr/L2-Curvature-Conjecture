import Curvature.Cartan.CurvatureSign.Vectors
import Curvature.Optical.HessianProjection.Slab
import Curvature.Optical.PhaseSlab.MetricRule

/-!
# The bracket of vector fields on a normal slab

Preparation for `st:p1-geometry:frame`. The bracket of two vector fields on `J × Σ` is the
coordinate bracket in the product chart preferred at the point, with one-sided time derivatives at
an included endpoint. The spacetime connection has no torsion up to these endpoints. For `Σ = ℝ³`
the bracket is that of the manifold with boundary `J × ℝ³`.
-/

open Filter Set Module Manifold IsManifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open ClosedData (coords)
open Slab (side)

section General

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

/-- The bracket `[Y,Z]` of two vector fields on the slab. The differential of the preferred chart is
the identity at the point, so no change of frame is needed. -/
def slabBracket (J : Time.Domain) (Y Z : ℝ × M → ℝ × E) (p : ℝ × M) : ℝ × E :=
  lieBracketWithin ℝ (rep (preferred p) Y) (rep (preferred p) Z) (side J.carrier E)
    (coords (preferred p) p)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] (D : NormalSlab J E M) {p : ℝ × M}

/-- `𝐃_YZ - 𝐃_ZY = [Y,Z]`, also at the included endpoints. -/
theorem cov_bracket (hp : p.1 ∈ J.carrier) (Y Z : ℝ × M → ℝ × E) :
    D.cov p Z (Y p) - D.cov p Y (Z p) = slabBracket J Y Z p := by
  let χ := preferred (E := E) p
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := preferred_atlas p
  have hx : p.2 ∈ χ.source := preferred_source p
  let Q := D.chart hχ (isOpen_univ (X := ℝ))
  have hq : (coords χ p,(0:ℝ)) ∈ Q.R := ⟨point_region hp,mem_univ _⟩
  have hv (W : ℝ × M → ℝ × E) : rep χ W (coords χ p) = W p :=
    (rep_coords hx W).trans (frame_preferred p _)
  have hs : D.ΓIn χ (coords χ p) (Y p) (Z p) = D.ΓIn χ (coords χ p) (Z p) (Y p) :=
    LocalMetric.Γ_symm (P := Q) hq (Y p) (Z p)
  have hc (W : ℝ × M → ℝ × E) (X : ℝ × E) : D.cov p W X =
      fderivWithin ℝ (rep χ W) (side J.carrier E) (coords χ p) X +
        D.ΓIn χ (coords χ p) X (W p) := by
    rw [← hv W]
    rfl
  rw [hc,hc,hs,add_sub_add_right_eq_sub]
  change _ = fderivWithin ℝ (rep χ Z) (side J.carrier E) (coords χ p) (rep χ Y (coords χ p)) -
    fderivWithin ℝ (rep χ Y) (side J.carrier E) (coords χ p) (rep χ Z (coords χ p))
  rw [hv,hv]

end General

section Manifold

open Angular (Space Sphere ChartPlane)
open NormalData (Event)
open NormalizedPhase.Interval

set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-- On `J × ℝ³` the slab bracket is the bracket of the manifold with boundary. -/
theorem bracket_slab (P : PositivePhase D ChartPlane (univ : Set Sphere)) (θ : Sphere)
    {Y Z : ∀ q : J × Space, TangentSpace A q} {F G : Event → Event}
    (hF : Slab.Smooth J.carrier F) (hG : Slab.Smooth J.carrier G)
    (hY : ∀ q, dι q (Y q) = F (incl q)) (hZ : ∀ q, dι q (Z q) = G (incl q)) (q : J × Space) :
    dι q (mlieBracket A Y Z q) = slabBracket J F G (incl q) := by
  have ht := Cartan.torsion (nullSetting P θ).metric.toSmoothMetric Y Z q
  have h₁ := null_der P θ q hG hZ (Y q)
  have h₂ := null_der P θ q hF hY (Z q)
  rw [hY] at h₁
  rw [hZ] at h₂
  rw [← ht,← cov_bracket D (incl_mem q).1,← h₁,← h₂]
  exact map_sub _ _ _

end Manifold

end Curvature.Optical.Canonical
