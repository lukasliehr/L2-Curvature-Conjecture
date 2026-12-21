import Curvature.Registration.EndModel.Translation

/-!
# A single geometric reference on the open cylinder

For `st:fd217-1:registration`, both reversed caps will use this
same metric and orientation. The matching conditions are statements
on the original labelled manifold.
-/

open Filter Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.EndModel

open Scalar (Target)
open Harmonic (X)
open Sobolev (axis)
open SmallGraph (cylinder openCylinder modelField origin)

local notation "D₄" => 𝓘(ℝ,Target)
local notation "S" => 𝓘(ℝ,X)

namespace Cylinder

variable {a B : ℝ} {G : Target → Chart.Form Target} (H : Cylinder a B G)

include H

theorem lorentz : IsLorentzian D₄ (modelField a G) :=
  lorentzian H.regular H.model H.space

def orient : DivCurl.TimeOrientation D₄ (modelField a G) := orientation H.model

theorem future (q : openCylinder a) : H.orient.future q (axis 0) :=
  EndModel.future H.model q

theorem vacuumField : H.lorentz.toSmoothMetric.Vacuum :=
  vacuum_model H.lorentz H.regular H.vacuum

def reference : Reference (openCylinder a) :=
  SmallGraph.IdentityChart.model (origin H.height) H.lorentz H.orient H.future
    (fun q => H.space q q.property) H.vacuumField

theorem target : H.reference.V = cylinder a 6 :=
  SmallGraph.IdentityChart.target (origin H.height)

theorem agree : EqOn H.reference.G G (cylinder a 6) :=
  SmallGraph.IdentityChart.metric_eq (origin H.height) H.lorentz H.orient H.future
    (fun q => H.space q q.property) H.vacuumField (G := G) (fun _ => rfl)

theorem base_mem {x : X} (hx : ‖x‖ < 6) : Einstein.point 0 x ∈ cylinder a 6 :=
  ⟨by simpa using H.height,by simpa using hx⟩

theorem zero_mem {x : X} (hx : ‖x‖ < 6) : x ∈ H.reference.zeroDomain :=
  H.target.ge (H.base_mem hx)

end Cylinder

structure Match (D : MaximalData) (x : D.M) (a B : ℝ) (G : Target → Chart.Form Target)
    (χ : OpenPartialHomeomorph D.M X) : Prop extends Cylinder a B G where
  chart : χ ∈ maximalAtlas S ∞ D.M
  target : χ.target = ball 0 5
  centre : x ∈ χ.source
  zero : χ x = 0
  first : ∀ q ∈ χ.source, inducedField S D₄ (toCylinder.reference.zeroLevel ∘ χ)
    toCylinder.reference.g q = D.g q
  second : ∀ q ∈ χ.source, inducedField S D₄ (toCylinder.reference.zeroLevel ∘ χ)
    toCylinder.reference.k q = (-D.k) q

end Curvature.Registration.EndModel
