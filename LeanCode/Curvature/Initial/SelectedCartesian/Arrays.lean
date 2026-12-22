import Curvature.Initial.SelectedCartesian.Physical

/-!
# Round derivatives in the Cartesian array conventions

The three arrays use the fixed orthonormal angular frame. They
are defined before the graph and cap witnesses are chosen and
specialize definitionally to the packet representatives.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCartesian
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open AngularChain (d)

variable {g : Field} {u : Inversion.Seed}
    (r : Bounds.Regular g u) (w : Sphere) (x : Ambient)

def da : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => d (fun z => r.a z x) w (CapArea.frame w i)

def dN : EuclideanSpace ℝ (Fin 2 × Fin 3) :=
  WithLp.toLp 2 fun i =>
    d (fun z => r.N z x - z.val) w (CapArea.frame w i.1) i.2

def dTheta : EuclideanSpace ℝ (Fin 2 × Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun i =>
    d (fun z => r.theta z x (axis i.2.1) (axis i.2.2)) w (CapArea.frame w i.1)

variable {P : PacketInput.Parameters} {ε : ℝ} (B : PacketInput.Base P ε)

theorem da_eq : da B.graph.toRegular w = B.angularLapse w := rfl
theorem dN_eq : dN B.graph.toRegular w = B.angularError w := rfl
theorem dTheta_eq : dTheta B.graph.toRegular w = B.geometry.dTheta w := rfl

theorem da_apply (i : Fin 2) :
    da r w x i = d (fun z => r.a z x) w (CapArea.frame w i) := rfl

theorem dN_apply (i : Fin 2) (j : Fin 3) :
    dN r w x (i,j) = d (fun z => r.N z x - z.val) w (CapArea.frame w i) j := rfl

theorem dTheta_apply (i : Fin 2) (j k : Fin 3) :
    dTheta r w x (i,j,k) = d (fun z => r.theta z x (axis j) (axis k)) w (CapArea.frame w i) := rfl

end Curvature.Initial.SelectedCartesian
