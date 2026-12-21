import Curvature.Initial.ForcedStrip.FirstTheta.Riccati.Projected
import Curvature.Initial.ForcedStrip.FirstTheta.Riccati.Terms

/-!
# First variation of the projected Riccati equation

Lemma 49.23 (`st:initial-angular:first-T`). Differentiate on a
neighbourhood of zero on which the base point remains interior.
The unvaried Hessian in the derivative of the reciprocal term
is the intrinsic leaf Hessian.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta.Riccati
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient} (hx : x ∈ F.inside w)
    {X Y : Ambient} (hX : F.du w x X = 0) (hY : F.du w x Y = 0)
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "T" => F.T₁ w g d
local notation "P" => F.projection g
local notation "ω" => d.arc

include H hx hX hY

theorem weighted_deriv :
    HasDerivAt (fun t => (F.a g (ω t) x)⁻¹ *
      (F.hessian g (ω t) (F.a g (ω t)) x (P (ω t) x X) (P (ω t) x Y) -
        F.q g (ω t) x * F.theta g (ω t) x X Y))
      ((-(a x)⁻¹ ^ 2 * v x) * F.hessianP g w a x X Y +
        (a x)⁻¹ * hessianVariation F g w d x X Y) 0 := by
  have ha := (H.lapse_jet d hx).inv (H.inverse.a_pos H.ambient.data.positive w hx.1).ne'
  have he := ha.first.mul (hessian_deriv H d hx hX hY)
  have hp := F.projection_fixed w H.ambient.data.positive H.inverse hx.1
  rw [d.arc_zero,hp X hX,hp Y hY,H.hessian_tangent hx.1
    ((H.inverse.joint_a H.ambient).restrict w) hX hY,Phase.q,
    mul_comm (F.theta g w x X Y),add_sub_cancel_right] at he
  exact he

theorem first_identity :
    covTwo (F.tensorN g w T x) X Y + normalError F g w d x X Y +
      ((-(a x)⁻¹ ^ 2 * v x) * F.hessianP g w a x X Y +
        (a x)⁻¹ * hessianVariation F g w d x X Y) +
      squareVariation F g w d x X Y + curvatureVariation F g w d x X Y = 0 := by
  have hd := (((normal_deriv H d hx hX hY).add (weighted_deriv H d hx hX hY)).add
    (square_deriv H d hx X Y)).add (curvature_deriv H d hx hX hY)
  have hz := hd.congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ))
    ((H.inverse.arc_inside d hx).mono fun _ ht => (projected H ht X Y).symm)
  exact hz.unique (hasDerivAt_const _ _)

end Curvature.Initial.ForcedStrip.FirstTheta.Riccati
