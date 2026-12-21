import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Basic
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Products

/-!
# Products in the second normal derivative of W

Lemma 49.16 (`st:initial-angular:r-forcing`), part 4. The remainder
groups the five products in the first derivative of W. Terms in r p
cancel between the projected gradient and the final product.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo covTwoL sharp sharp_pair regular_prod)
open VectorTrace.Elliptic (covTwo_theta)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

section
variable (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient)
local notation "N" => F.N g w x
local notation "W" => F.W w g d
local notation "U" => F.vectorN g w W x
local notation "L" => (F.a g w x)⁻¹
local notation "p" => F.dP g w (F.a g w)
local notation "t" => F.dP g w (F.v w g d) x
local notation "v" => F.v w g d x
local notation "q" => F.q g w x
local notation "b" => h F g w d
local notation "gₓ" => form (g x)

namespace Velocity

def shapeRate := sharp (g x) (F.tensorN g w (F.thetaArray g w) x) (W x) + F.shape g w x U

def gradientPart := ((L^2 * q) • t + L • F.shape g w x t) -
    (L^2 * gₓ (p x) t) • N

def qPart := (-(L^2 * q^2)) • W x + (L*q) • U

def hPart := (-(L^2 * q * b x) + L * F.nScalar g w b x) • N +
    (L * b x) • F.alpha g w x

def lapsePart := (-(2 * L^3 * q * v)) • p x + (L^2 * v) • F.vectorN g w p x

end Velocity

def remainder := -Velocity.shapeRate F g w d x + Velocity.gradientPart F g w d x +
  Velocity.qPart F g w d x + Velocity.hPart F g w d x + Velocity.lapsePart F g w d x

end

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "U" => F.vectorN g w W
local notation "p" => F.dP g w (F.a g w)
local notation "θ" => F.thetaArray g w
local notation "S" => F.S w

include H

theorem regular_vectorN {V : Ambient → Ambient} (hv : Regular S V) :
    Regular S (F.vectorN g w V) := by
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hd := (hv.differential (F.unique w)).apply hn
  have hc := (((H.ambient.joint_connection F).restrict w).apply hn).apply hv
  exact (regular_prod hd hc).post (contDiff_fst.add contDiff_snd)

theorem regular_U : Regular S U := regular_vectorN H (H.inverse.regular_W H.ambient d)

theorem regular_h : Regular S (h F g w d) :=
  (((H.ambient.joint_form F).restrict w).apply (H.inverse.regular_W H.ambient d)).apply
    ((H.inverse.joint_dP_a H.ambient).restrict w)

theorem regular_shape_W : Regular S (fun z => F.shape g w z (W z)) := by
  simp_rw [FirstNormal.shape_eq H]
  exact ((H.ambient.joint_inverse F).restrict w).apply
    ((((H.inverse.joint_thetaArray H.ambient).restrict w).post covTwoL.contDiff).apply
      (H.inverse.regular_W H.ambient d))

theorem normal_pair (hx : x ∈ S) {A B : Ambient → Ambient} (hA : Regular S A)
    (hB : Regular S B) :
    F.nScalar g w (fun z => form (g z) (A z) (B z)) x =
      form (g x) (F.vectorN g w A x) (B x) + form (g x) (A x) (F.vectorN g w B x) := by
  have hg := (contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth
    ).differentiable (by simp) x
  have hu := (hA.smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hv := (hB.smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hh := DFunLike.congr_fun (((hg.hasFDerivAt.hasFDerivWithinAt.clm_apply hu).clm_apply hv
    ).fderivWithin (F.unique w x hx)) (N x)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply] at hh
  rw [(Local.of_radius H.ambient.data).patch.chart.compatible (mem_univ _)] at hh
  rw [F.nScalar_eq H.ambient.data.positive]
  change fderivWithin ℝ (fun z => field g z (A z) (B z)) S x (N x) =
    field g x (F.vectorN g w A x) (B x) + field g x (A x) (F.vectorN g w B x)
  rw [hh,Phase.vectorN,Phase.vectorN,Phase.vectorD,Phase.vectorD,map_add,map_add,add_apply]
  ring

theorem h_normal (hx : x ∈ S) :
    F.nScalar g w (h F g w d) x =
      form (g x) (U x) (p x) + form (g x) (W x) (F.vectorN g w p x) :=
  normal_pair H hx (H.inverse.regular_W H.ambient d) ((H.inverse.joint_dP_a H.ambient).restrict w)

theorem shape_W_normal (hx : x ∈ S) :
    F.vectorN g w (fun z => F.shape g w z (W z)) x = Velocity.shapeRate F g w d x := by
  have hp := H.ambient.data.positive
  apply (RicciCoordinates.form_invertible (hp x).det_pos.ne').injective
  ext1 Z
  let V := fun z => F.shape g w z (W z)
  have he : (fun z => form (g z) (V z) Z) = fun z => covTwo (θ z) (W z) Z := by
    funext z
    rw [show V z = F.shape g w z (W z) from rfl,F.shape_pair hp,covTwo_theta]
    rfl
  have hZ := (JointRegular.constant (F := F) Z).restrict w
  have hh := normal_pair H hx (regular_shape_W H d) hZ
  change F.nScalar g w (fun z => form (g z) (V z) Z) x = _ at hh
  rw [he,F.nScalar_eq hp,FirstNormal.covTwo_product
    ((H.inverse.joint_thetaArray H.ambient).restrict w) (H.inverse.regular_W H.ambient d)
    hZ hx,F.shape_pair hp] at hh
  rw [Velocity.shapeRate,map_add,add_apply,sharp_pair (hp x),F.shape_pair hp]
  simp only [Phase.tensorN,Phase.vectorN,covTwo_theta,Phase.thetaForm_apply] at hh ⊢
  linear_combination -hh

end Curvature.Initial.ForcedStrip.Forcing
