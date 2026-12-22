import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Closed

/-!
# Acceleration variations on both closed faces

Lemma 49.26 (`st:initial-angular:Z-bounds`). The joint local phase
extensions give smooth variations of the projected gradient. Taking
the restrictions of the interior identities therefore keeps every
normal term also on the two caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (frame length)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open FirstNormal (outer outer_apply outer_length closed_eq)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "v₂" => F.secondLapse w g d
local notation "D" => F.T₁ w g d
local notation "T" => F.T₂ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "α₁" => F.δα w g d 1
local notation "α₂" => F.δα w g d 2
local notation "L" => F.leafFrame g w
local notation "m" => normalForm F g w T
local notation "β" => B F g w d

local notation "a" => F.a g w
local notation "q" => F.q g w
local notation "p" => F.dP g w (F.a g w)
local notation "v" => F.v w g d
local notation "r" => F.r w g d
local notation "Dₓ" => fderivWithin ℝ

include H

theorem regular_delta_p (i : ℕ) : Regular S (F.δp w g d i) :=
  (H.inverse.joint_dP_a H.ambient).variation H.inverse d i

theorem projected_gradient_variations (hx : x ∈ S) :
    F.δp w g d 1 x = F.dP g w v x - q x • W x - Dₓ a S x (W x) • N x ∧
    F.δp w g d 2 x = F.dP g w v₂ x - (2 * r x) • W x -
      (2 * Dₓ v S x (W x)) • N x - q x • Z x - Dₓ a S x (Z x) • N x -
      (2 * Dₓ a S x (W x)) • W x := by
  have hp (i) := (regular_delta_p H d i).smooth.continuousOn
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.continuousOn
  have hw := (H.inverse.regular_W H.ambient d).smooth.continuousOn
  have hz := (H.inverse.regular_Z H.ambient d).smooth.continuousOn
  have ha := (((H.inverse.joint_a H.ambient).restrict w).differential (F.unique w)).smooth.continuousOn
  have hv := H.inverse.regular_v H.ambient d
  have hd := (hv.differential (F.unique w)).smooth.continuousOn
  have h₁ := (regular_dP H hv).smooth.continuousOn
  have h₂ := (regular_dP H (H.inverse.regular_secondLapse H.ambient d)).smooth.continuousOn
  have hq := ((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn
  have hr := (H.inverse.regular_r H.ambient d).smooth.continuousOn
  have ht := continuousOn_const (s := S) (c := (2:ℝ))
  exact ⟨closed_eq (hp 1) ((h₁.sub (hq.smul hw)).sub ((ha.clm_apply hw).smul hn))
      (fun _ hy => (H.projected_gradient_variations d hy).1) hx,
    closed_eq (hp 2)
      (((((h₂.sub ((ht.mul hr).smul hw)).sub ((ht.mul (hd.clm_apply hw)).smul hn)).sub
        (hq.smul hz)).sub ((ha.clm_apply hz).smul hn)).sub ((ht.mul (ha.clm_apply hw)).smul hw))
      (fun _ hy => (H.projected_gradient_variations d hy).2) hx⟩

theorem acceleration_variations (hx : x ∈ S) :
    α₁ x = ((a x)⁻¹^2 * v x) • p x - (a x)⁻¹ • F.δp w g d 1 x ∧
    α₂ x = ((a x)⁻¹^2 * v₂ x - 2 * (a x)⁻¹^3 * (v x)^2) • p x +
      (2 * (a x)⁻¹^2 * v x) • F.δp w g d 1 x - (a x)⁻¹ • F.δp w g d 2 x := by
  have hc (i) := (regular_alpha H d i).smooth.continuousOn
  have hd (i) := (regular_delta_p H d i).smooth.continuousOn
  have hi := ((H.inverse.joint_a H.ambient).restrict w).smooth.continuousOn.inv₀
    (fun z hz => (H.inverse.a_pos H.ambient.data.positive w hz).ne')
  have hp := ((H.inverse.joint_dP_a H.ambient).restrict w).smooth.continuousOn
  have hv := (H.inverse.regular_v H.ambient d).smooth.continuousOn
  have hw := (H.inverse.regular_secondLapse H.ambient d).smooth.continuousOn
  have ht := continuousOn_const (s := S) (c := (2:ℝ))
  exact ⟨closed_eq (hc 1) ((((hi.pow 2).mul hv).smul hp).sub (hi.smul (hd 1)))
      (fun _ hy => (H.acceleration_variations d hy).1) hx,
    closed_eq (hc 2) ((((((hi.pow 2).mul hw).sub
      ((ht.mul (hi.pow 3)).mul (hv.pow 2))).smul hp).add
      (((ht.mul (hi.pow 2)).mul hv).smul (hd 1))).sub (hi.smul (hd 2)))
      (fun _ hy => (H.acceleration_variations d hy).2) hx⟩

end Curvature.Initial.ForcedStrip.SecondNormal
