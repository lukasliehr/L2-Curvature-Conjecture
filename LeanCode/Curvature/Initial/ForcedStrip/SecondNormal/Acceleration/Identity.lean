import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Acceleration
import Curvature.Initial.ForcedStrip.Forcing.Velocity.Basic

/-!
# Differentiating the first acceleration variation on the closed strip

Lemma 49.26 (`st:initial-angular:Z-bounds`), part 1. Multiply the
first acceleration identity by a before taking spatial derivatives.
This avoids derivatives of reciprocal powers, and every derivative
is the within-strip derivative at both caps.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Acceleration
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (regular_dP regular_prod)
open Forcing (h regular_h)

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient} (hx : x ∈ F.S w)

local notation "a" => F.a g w
local notation "p" => F.dP g w a
local notation "q" => F.q g w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "v" => F.v w g d
local notation "t" => F.dP g w v
local notation "α" => F.alpha g w
local notation "β" => F.δα w g d 1
local notation "b" => h F g w d
local notation "S" => F.S w
local notation "D" => F.vectorD g w
local notation "∂ₓ" => fderivWithin ℝ

include H hx

theorem variation_eq :
    β x = F.vectorN g w W x + F.shape g w x (W x) := by
  rw [FirstNormal.normal_eq H d hx,(acceleration_variations H d hx).1,
    (projected_gradient_variations H d hx).1,FirstNormal.W_lapse H d hx]
  module

theorem weighted :
    a x • β x + v x • α x + t x = q x • W x + b x • N x := by
  have ha := (H.inverse.a_pos H.ambient.data.positive w hx).ne'
  rw [(acceleration_variations H d hx).1,(projected_gradient_variations H d hx).1,
    FirstNormal.W_lapse H d hx,H.alpha_eq hx,h,smul_sub,smul_smul,smul_smul,
    mul_inv_cancel₀ ha,one_smul,← mul_assoc,show a x * (a x)⁻¹^2 = (a x)⁻¹ by
      rw [sq,← mul_assoc,mul_inv_cancel₀ ha,one_mul]]
  module

theorem pairing (Y : Ambient) :
    ∂ₓ b S x Y = form (g x) (D W x Y) (p x) + form (g x) (W x) (D p x Y) := by
  have hg := (contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth
    ).differentiable (by simp) x
  have hw := ((H.inverse.regular_W H.ambient d).smooth.differentiableOn
    (by simp) _ hx).hasFDerivWithinAt
  have hp := (((H.inverse.joint_dP_a H.ambient).restrict w).smooth.differentiableOn
    (by simp) _ hx).hasFDerivWithinAt
  have hh := DFunLike.congr_fun (((hg.hasFDerivAt.hasFDerivWithinAt.clm_apply hw).clm_apply hp
    ).fderivWithin (F.unique w x hx)) Y
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply] at hh
  rw [(Local.of_radius H.ambient.data).patch.chart.compatible (mem_univ _)] at hh
  change ∂ₓ (fun z => field g z (W z) (p z)) S x Y =
    field g x (D W x Y) (p x) + field g x (W x) (D p x Y)
  rw [hh,Phase.vectorD,Phase.vectorD,map_add,map_add,add_apply]
  ring

theorem derivative (Y : Ambient) :
    a x • D β x Y =
      ((∂ₓ q S x Y • W x + q x • D W x Y) +
        (∂ₓ b S x Y • N x + b x • D N x Y)) -
      (∂ₓ a S x Y • β x + (∂ₓ v S x Y • α x + v x • D α x Y) + D t x Y) := by
  have ha := ((H.inverse.joint_a H.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  have hb := (regular_alpha H d 1).smooth.differentiableOn (by simp) _ hx
  have hv := (H.inverse.regular_v H.ambient d).smooth.differentiableOn (by simp) _ hx
  have hc := ((H.inverse.joint_alpha H.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  have ht := (regular_dP H (H.inverse.regular_v H.ambient d)).smooth.differentiableOn (by simp) _ hx
  have hq := ((H.inverse.joint_q H.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  have hw := (H.inverse.regular_W H.ambient d).smooth.differentiableOn (by simp) _ hx
  have hh := (regular_h H d).smooth.differentiableOn (by simp) _ hx
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  have he : EqOn (fun z => a z • β z + v z • α z + t z) (fun z => q z • W z + b z • N z) S :=
    fun _ hz => weighted H d hz
  have hd := DFunLike.congr_fun (fderivWithin_congr (𝕜 := ℝ) he (he hx)) Y
  have hΓ := congrArg (Chart.christoffel (field g) x Y) (weighted H d hx)
  have hu := F.unique w x hx
  change ∂ₓ (a • β + v • α + t) S x Y = ∂ₓ (q • W + b • N) S x Y at hd
  rw [fderivWithin_add hu ((ha.smul hb).add (hv.smul hc)) ht,
    fderivWithin_add hu (ha.smul hb) (hv.smul hc),
    fderivWithin_add hu (hq.smul hw) (hh.smul hn)] at hd
  simp only [fderivWithin_smul hu ha hb,fderivWithin_smul hu hv hc,
    fderivWithin_smul hu hq hw,fderivWithin_smul hu hh hn,
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply] at hd
  simp only [map_add,map_smul] at hΓ
  simp only [Phase.vectorD,smul_add]
  linear_combination (norm := module) hd + hΓ

end Curvature.Initial.ForcedStrip.SecondNormal.Acceleration
