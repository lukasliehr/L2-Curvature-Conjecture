import Curvature.Initial.Bounds.Geometry

/-!
# Agreement of the increasing normals and second forms on the open core
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalSeed
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q c)
open Optical (Dx Dxx phaseMap PhaseSpace)
open Optical.NormalData (ChartBounds signed signs plus minus column column_apply column_norm)
open RicciCoordinates (form field)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {g h : Field} {u : Seed} {K : ℝ} {w : Sphere} {x : Space}

variable (G : Bounds.Regular g u) (H : Bounds.Regular h u) (he : g =ᶠ[𝓝 x] h)

include he

theorem form_germ :
    G.cartesian.dot =ᶠ[𝓝 x] H.cartesian.dot := by
  filter_upwards [he] with y hy
  exact congrArg form hy

theorem gradient_germ (w : Sphere) :
    G.cartesian.grad (G.phase w).u =ᶠ[𝓝 x] H.cartesian.grad (H.phase w).u := by
  filter_upwards [form_germ G H he] with y hy
  unfold Double.Metric.grad Chart.scalarGradient
  rw [hy]
  rfl

theorem lapse_germ (w : Sphere) : G.a w =ᶠ[𝓝 x] H.a w := by
  filter_upwards [gradient_germ G H he w,he] with y hy hg
  change (Continuity.length (g y) (G.cartesian.grad (G.phase w).u y))⁻¹ =
    (Continuity.length (h y) (H.cartesian.grad (H.phase w).u y))⁻¹
  rw [hy,hg]

theorem normal_germ (w : Sphere) : G.N w =ᶠ[𝓝 x] H.N w := by
  filter_upwards [gradient_germ G H he w,lapse_germ G H he w] with y hy ha
  exact congrArg₂ (· • ·) ha hy

theorem connection : G.cartesian.Γ x = H.cartesian.Γ x := by
  have hh := form_germ G H he
  rw [Double.Metric.Γ,Double.Metric.Γ,Chart.christoffel,Chart.christoffel,
    hh.self_of_nhds,hh.fderiv_eq]

theorem projection (w : Sphere) : G.project w x = H.project w x := by
  have hg := (form_germ G H he).self_of_nhds
  have hn := (normal_germ G H he w).self_of_nhds
  unfold Bounds.Regular.project Double.Phase.project
  unfold Bounds.Regular.N at hn
  rw [hn,hg]

theorem normal_derivative (w : Sphere) :
    G.cartesian.nabla (G.N w) x = H.cartesian.nabla (H.N w) x := by
  have hn := normal_germ G H he w
  rw [Double.Metric.nabla,Double.Metric.nabla,hn.fderiv_eq,hn.self_of_nhds,connection G H he]

theorem core (w : Sphere) : G.a w x = H.a w x ∧ G.N w x = H.N w x ∧
    G.theta w x = H.theta w x := by
  refine ⟨(lapse_germ G H he w).self_of_nhds,(normal_germ G H he w).self_of_nhds,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro z
  change G.cartesian.dot x (G.cartesian.nabla (G.N w) x (G.project w x v)) (G.project w x z) =
    H.cartesian.dot x (H.cartesian.nabla (H.N w) x (H.project w x v)) (H.project w x z)
  rw [projection G H he,normal_derivative G H he,(form_germ G H he).self_of_nhds]

end Curvature.Initial.PhysicalSeed
