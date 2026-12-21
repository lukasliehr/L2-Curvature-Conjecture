import Curvature.Initial.ForcedStrip.Forcing.Velocity.Products
import Curvature.Initial.ForcedStrip.Forcing.Velocity.Gradient

/-!
# Separation of the two weak normal derivatives

Lemma 49.16 (`st:initial-angular:r-forcing`), part 4. Differentiate
the full velocity on the strip. The derivative of the v p term has
a contribution L² r p which cancels its negative from the derivative
of the projected gradient. Thus only d_P r and N q remain outside
the remainder.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Velocity

private theorem expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L q Q b B v r c : ℝ) (N W U t p dt dp z X α : E) :
    -z - ((-(L^2)*q) • t + L • (dt - X + (L*c) • N + (L*r) • p)) +
      ((-(L^2)*q*q + L*Q) • W + (L*q) • U) +
      ((-(L^2)*q*b + L*B) • N + (L*b) • α) +
      (((-(L^2)*q*L + L*(-(L^2)*q))*v + (L*L)*r) • p + (L*L*v) • dp) =
    (-L) • dt + (L*Q) • W +
      (-z + (((L^2*q) • t + L • X) - (L^2*c) • N) +
        ((-(L^2*q^2)) • W + (L*q) • U) +
        ((-(L^2*q*b) + L*B) • N + (L*b) • α) +
        ((-(2*L^3*q*v)) • p + (L^2*v) • dp)) := by
  module

end Velocity

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "U" => F.vectorN g w W
local notation "a" => F.a g w
local notation "L" => (a x)⁻¹
local notation "p" => F.dP g w a
local notation "v" => F.v w g d
local notation "t" => F.dP g w v
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "Q" => F.nScalar g w q
local notation "b" => h F g w d
local notation "gₓ" => form (g x)
local notation "Dₙ" => F.nScalar g w

include H

theorem velocity_eq (hx : x ∈ F.S w) :
    F.vectorN g w U x = (-L) • F.dP g w r x + (L * Q x) • W x + remainder F g w d x := by
  have hv := H.inverse.regular_v H.ambient d
  have hl := Velocity.inverse H hx
  have h₀ := (Velocity.vector (g := g) hx (regular_shape_W H d)).neg hx
  have h₁ := hl.smul H hx (Velocity.vector hx (VectorTrace.regular_dP H hv))
  have h₂ := (hl.mul H hx (Velocity.scalar hx ((H.inverse.joint_q H.ambient).restrict w))).smul
    H hx (Velocity.vector hx (H.inverse.regular_W H.ambient d))
  have h₃ := (hl.mul H hx (Velocity.scalar hx (regular_h H d))).smul H hx
    (Velocity.vector hx ((H.inverse.joint_N H.ambient).restrict w))
  have h₄ := ((hl.mul H hx hl).mul H hx (Velocity.scalar hx hv)).smul H hx
    (Velocity.vector hx ((H.inverse.joint_dP_a H.ambient).restrict w))
  have h₅ := (((h₀.sub hx h₁).add hx h₂).add hx h₃).add hx h₄
  have he := h₅.congr hx (Z := U) (by
    intro z hz
    rw [FirstNormal.normal_eq H d hz,pow_two]
    rfl)
  rw [he,shape_W_normal H d hx,projected_gradient_normal H hx hv]
  exact Velocity.expand L (q x) (Q x) (b x) (Dₙ b x) (v x) (r x) (gₓ (p x) (t x))
    (N x) (W x) (U x) (t x) (p x) (F.dP g w r x) (F.vectorN g w p x)
    (Velocity.shapeRate F g w d x) (F.shape g w x (t x)) (F.alpha g w x)

end Curvature.Initial.ForcedStrip.Forcing
