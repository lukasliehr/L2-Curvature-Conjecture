import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Hessian
import Curvature.Initial.ForcedStrip.Angular.Projected

/-!
# Normal derivative of the tangential gradient

Lemma 49.16 (`st:initial-angular:r-forcing`), part 4. Use the mixed and
normal Hessian identities on the closed strip. The derivative of the
normal component of the gradient cancels before estimating the source.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {x : Ambient} (hx : x ∈ F.S w)
    {f : Ambient → ℝ} (hf : Regular (F.S w) f)
local notation "N" => F.N g w x
local notation "L" => (F.a g w x)⁻¹
local notation "p" => F.dP g w (F.a g w) x
local notation "t" => F.dP g w f x
local notation "r" => F.nScalar g w f
local notation "gₓ" => form (g x)
include H hx hf

theorem gradient_normal :
    F.vectorN g w (F.gradScalar g w f) x =
      F.gradScalar g w r x - F.shape g w x t + (L * gₓ p t) • N := by
  let V := F.vectorN g w (F.gradScalar g w f) x
  let B := F.gradScalar g w r x - F.shape g w x t + (L * gₓ p t) • N
  have hp := H.ambient.data.positive
  have he (Z) (hZ : F.du w x Z = 0) : gₓ V Z = gₓ B Z := by
    have hz := F.projected_unit hp w x Z (H.inverse.unit hp w hx)
    rw [F.projection_fixed w hp H.inverse hx _ hZ,form_symm (H.ambient.data.metric_symm x)] at hz
    change F.hessian g w f x N Z = gₓ B Z
    unfold B
    rw [H.hessian_mixed hx hf hZ,map_add,map_sub,add_apply,sub_apply,F.scalar_musical hp,
      F.shape_pair hp,H.theta_symm hx t Z,map_smul,smul_apply,hz,smul_zero,add_zero]
  have hn : gₓ V N = gₓ B N := by
    change F.hessian g w f x N N = gₓ B N
    unfold B
    rw [H.hessian_normal hx hf,map_add,map_sub,add_apply,sub_apply,F.scalar_musical hp,
      F.shape_pair hp,(F.theta_normal hp w H.inverse hx t).2,sub_zero,map_smul,smul_apply,
      smul_eq_mul,H.inverse.unit hp w hx,mul_one,F.nScalar_eq hp w x r]
  apply (RicciCoordinates.form_invertible (hp x).det_pos.ne').injective
  ext1 Z
  change gₓ V Z = gₓ B Z
  have hz := he _ (F.projected_tangent w hp H.inverse hx Z)
  rw [Phase.projection,map_sub,map_sub,map_smul,map_smul,hn] at hz
  exact sub_left_inj.mp hz

theorem projected_gradient_normal :
    F.vectorN g w (F.dP g w f) x =
      F.dP g w r x - F.shape g w x t + (L * gₓ p t) • N + (L * r x) • p := by
  have he := FirstTheta.Bounds.derivative H hf hx N
  change F.vectorN g w (F.dP g w f) x = F.vectorN g w (F.gradScalar g w f) x -
    fderivWithin ℝ r (F.S w) x N • N - r x • F.alpha g w x at he
  rw [he,gradient_normal H hx hf,H.alpha_eq hx,H.dP_eq w r,
    F.nScalar_eq H.ambient.data.positive w x r]
  module

end Curvature.Initial.ForcedStrip.Forcing
