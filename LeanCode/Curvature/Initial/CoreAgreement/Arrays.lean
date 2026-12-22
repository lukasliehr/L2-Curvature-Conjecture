import Curvature.Initial.CoreAgreement.Angular
import Curvature.Initial.SelectedCartesian.Angular
import Curvature.Initial.SelectedRound.Hessian

/-!
# Core angular arrays in the Cartesian basis

Use the same orthonormal pair in the angular slot for the strip
and for the graph Sobolev norms. The graph interval, metric and
angular direction do not change under spatial differentiation.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CoreAgreement
open Parabolic.Graph (Field Ambient Label Plane)
open Angular (Sphere planeAt)
open Annulus (Parameters CutoffInput)
open StripSelection (Frame phase)
open CutoffData (U)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open RicciCoordinates (form field)
open Inversion (Seed)
open ForcedStrip (Phase Datum Direction Types AmbientTensor)
open SelectedCartesian (core core_open)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {τ : Types} {CL ε : ℝ} {w : Sphere} {x : Ambient} {g h k : Field} {u : Seed}
    {F : Phase} {r : Bounds.Regular h u}
open ForcedStrip.FirstNormal.Half (twoSlots)
open SelectedCartesian (da dN dTheta)


def direction (w : Sphere) (i : Fin 2) : Direction w :=
  SelectedRound.direction (CapArea.frame w i) ((CapArea.frame w).norm_eq_one i)

def stripLapse (F : Phase) (g : Field) (w : Sphere) (x : Ambient) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => F.v w g (direction w i) x

def stripError (F : Phase) (g : Field) (w : Sphere) (x : Ambient) :
    EuclideanSpace ℝ (Fin 2 × Fin 3) :=
  WithLp.toLp 2 fun i => (F.W w g (direction w i.1) x - (direction w i.1).e) i.2

def stripTheta (F : Phase) (g : Field) (w : Sphere) (x : Ambient) :
    EuclideanSpace ℝ (Fin 2 × Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun i => F.T₁ w g (direction w i.1) x (twoSlots i.2)

namespace Match
variable (m : Match g F r)
include m
variable (H : Datum τ CL ε g k F) (w : Sphere)
include H

theorem da : EqOn (SelectedCartesian.da r w) (stripLapse F g w) core :=
  fun _ hx => PiLp.ext fun i => m.v H (direction w i) hx

theorem dN : EqOn (SelectedCartesian.dN r w) (stripError F g w) core :=
  fun _ hx => PiLp.ext fun i => congrArg (fun y : Ambient => y i.2)
    (m.error H (direction w i.1) hx).1

theorem dTheta : EqOn (SelectedCartesian.dTheta r w) (stripTheta F g w) core :=
  fun _ hx => PiLp.ext fun i => m.component H (direction w i.1) hx i.2.1 i.2.2

theorem gradient_da : EqOn (classicalGradient (SelectedCartesian.da r w))
    (classicalGradient (stripLapse F g w)) core := gradient (m.da H w)

theorem gradient_dN : EqOn (classicalGradient (SelectedCartesian.dN r w))
    (classicalGradient (stripError F g w)) core := gradient (m.dN H w)

theorem gradient_dTheta : EqOn (classicalGradient (SelectedCartesian.dTheta r w))
    (classicalGradient (stripTheta F g w)) core := gradient (m.dTheta H w)

end Match
end Curvature.Initial.CoreAgreement
