import Curvature.Initial.ForcedStrip.Forcing.Joint.Bracket

/-!
# Divergence forms of the normal derivatives in J

Lemma 49.16 (`st:initial-angular:r-forcing`). The normal component
of the bracket contributes a second multiple of the acceleration in
the coefficient of Nq, in addition to differentiating the lapse
factor in the tangential divergence.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} (H : Datum τ CL ε g k F) (d : Direction w)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "K" => F.kNN g k w
local notation "Dₙ" => F.nScalar g w
local notation "S" => F.S w
local notation "L" => (fun y => (F.a g w y)⁻¹)
local notation "Dₓ" => fderivWithin ℝ

local notation "Y" => bracket F g w d
local notation "Q" => F.nScalar g w (F.q g w)
local notation "α" => F.alpha g w

include H

theorem N_WK (hx : x ∈ F.inside w) :
    Dₙ (fun y => Dₓ K S y (W y)) x =
      F.divP g w (fun y => Dₙ K y • W y) x -
        F.divP g w W x * Dₙ K x + Dₓ K S x (Y x) := by
  have hk : Regular S K := H.joint_kNN.restrict w
  have hn := (H.inverse.regular_nScalar H.ambient hk).smooth.differentiableOn (by simp) _ hx.1
  have hw := (H.inverse.regular_W H.ambient d).smooth.differentiableOn (by simp) _ hx.1
  rw [action_bracket H d hk hx,divP_mul H hx.1 hn hw (FirstNormal.W_tangent H d hx.1)]
  ring

theorem L_N_Wq (hx : x ∈ F.inside w) :
    (a x)⁻¹ * Dₙ (fun y => Dₓ q S y (W y)) x =
      F.divP g w (fun y => Q y • (L y • W y)) x -
        (F.divP g w (fun y => L y • W y) x +
          (a x)⁻¹ * form (g x) (α x) (W x)) * Q x +
        (a x)⁻¹ * form (g x) (Y x) (F.dP g w q x) := by
  have hp := H.ambient.data.positive
  have hq := (H.inverse.joint_q H.ambient).restrict w
  have hn := (H.inverse.regular_nScalar H.ambient hq).smooth.differentiableOn (by simp) _ hx.1
  have hw := (H.inverse.regular_W H.ambient d).smooth.differentiableOn (by simp) _ hx.1
  have hl : DifferentiableWithinAt ℝ L S x :=
    (((H.inverse.joint_a H.ambient).restrict w).smooth.differentiableOn (by simp) _ hx.1).inv
      (H.inverse.a_pos hp w hx.1).ne'
  have ht : F.du w x (L x • W x) = 0 := by
    rw [map_smul,FirstNormal.W_tangent H d hx.1,smul_zero]
  have he : form (g x) (Y x) (F.dP g w q x) =
      Dₓ q S x (Y x) + form (g x) (α x) (W x) * Q x := by
    rw [H.dP_eq, map_sub,map_smul,smul_eq_mul,form_symm (H.ambient.data.metric_symm x)
        (Y x) (F.gradScalar g w q x),F.scalar_musical hp,
      form_symm (H.ambient.data.metric_symm x) (Y x) (N x),normal_bracket H d hx.1]
    ring
  rw [action_bracket H d hq hx,divP_mul (V := fun z => L z • W z) H hx.1 hn (hl.smul hw) ht,map_smul,smul_eq_mul,he]
  ring

theorem divP_LW (hx : x ∈ F.inside w) :
    F.divP g w (fun y => L y • W y) x + (a x)⁻¹ * form (g x) (α x) (W x) =
      (a x)⁻¹ * F.H₁ w g d x - 3 * (a x)⁻¹^2 * h F g w d x := by
  have hp := H.ambient.data.positive
  have hw := (H.inverse.regular_W H.ambient d).smooth.differentiableOn (by simp) _ hx.1
  have ha := ((H.inverse.joint_a H.ambient).restrict w).smooth.differentiableOn (by simp) _ hx.1
  have hl := (hasDerivAt_inv (H.inverse.a_pos hp w hx.1).ne').comp_hasFDerivWithinAt x
    ha.hasFDerivWithinAt
  have hd : Dₓ L S x = -((a x)^2)⁻¹ • Dₓ a S x := hl.fderivWithin (F.unique w x hx.1)
  rw [divP_mul (f := L) H hx.1 hl.differentiableWithinAt hw (FirstNormal.W_tangent H d hx.1),
    H.divP_first d hx,hd,smul_apply,smul_eq_mul,FirstNormal.W_lapse H d hx.1,
    H.alpha_eq hx.1,map_smul,smul_apply,smul_eq_mul,form_symm (H.ambient.data.metric_symm x)
      (p x) (W x),h,inv_pow]
  ring

end Curvature.Initial.ForcedStrip.Forcing
