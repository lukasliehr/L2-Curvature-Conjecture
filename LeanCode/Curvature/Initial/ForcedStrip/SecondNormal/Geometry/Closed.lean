import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Basic

/-!
# The derivative map of Z at fixed ambient arguments

Lemma 49.26 (`st:initial-angular:Z-bounds`). Pass the full derivative
map to both faces before inserting the tangent and normal arguments.
The coefficient of the acceleration in the normal slot has negative
sign because the normal has unit length.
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

include H

theorem derivative_eq (hx : x ∈ S) (Y : Ambient) :
    F.vectorD g w Z x Y =
      sharp (g x) (T x) Y + endo (β x) Y + form (g x) Y (N x) • α₂ x := by
  have hc := (smooth_vectorDCLM H (H.inverse.regular_Z H.ambient d)).continuousOn
  have ht := (H.inverse.regular_T₂ H.ambient d).post covTwoL.contDiff
  have hy := (JointRegular.constant (F := F) Y).restrict w
  have hs := (((H.ambient.joint_inverse F).restrict w).apply (ht.apply hy)).smooth.continuousOn
  have hb := (((regular_B H d).post endoL.contDiff).apply hy).smooth.continuousOn
  have hn := ((((H.ambient.joint_form F).restrict w).apply hy).apply
    ((H.inverse.joint_N H.ambient).restrict w)).smooth.continuousOn
  refine closed_eq (hc.clm_apply continuousOn_const)
    ((hs.add hb).add (hn.smul (regular_alpha H d 2).smooth.continuousOn)) ?_ hx
  intro y hm
  have hu : F.δshape w g d 2 y Y = sharp (g y) (T y) Y := by
    apply (RicciCoordinates.form_invertible (H.ambient.data.positive y).det_pos.ne').injective
    ext1 V
    rw [(H.shape_variation_pair d hm Y V).2,sharp_pair (H.ambient.data.positive y),
      SecondLapse.T₂_apply H d hm]
  change F.vectorD g w Z y Y =
    sharp (g y) (T y) Y + endo (β y) Y + form (g y) Y (N y) • α₂ y
  rw [(H.normal_derivative_map d hm Y).2,hu,B_apply H d,add_assoc _ _ ((2*_) • _)]

theorem tangent_eq (hx : x ∈ S) (Y : Ambient) (hY : F.du w x Y = 0) :
    F.vectorD g w Z x Y = sharp (g x) (T x) Y + endo (β x) Y := by
  have hp := H.ambient.data.positive
  have hn := F.projected_unit hp w x Y (H.inverse.unit hp w hx)
  rw [F.projection_fixed w hp H.inverse hx _ hY] at hn
  rw [derivative_eq H d hx,hn,zero_smul,add_zero]

theorem normal_Z (hx : x ∈ S) :
    form (g x) (N x) (Z x) = -form (g x) (W x) (W x) := by
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hz := H.inverse.regular_Z H.ambient d
  have hw := H.inverse.regular_W H.ambient d
  have hg := (H.ambient.joint_form F).restrict w
  exact closed_eq ((hg.apply hn).apply hz).smooth.continuousOn
    ((hg.apply hw).apply hw).smooth.continuousOn.neg
    (fun _ hm => (H.normalize_normal d hm).2) hx

theorem m_sharp (hx : x ∈ S) :
    (form (g x)).inverse (covOne (m x)) =
      (-2:ℝ) • sharp (g x) (D x) (W x) - F.shape g w x (Z x) := by
  have hi := RicciCoordinates.form_invertible (H.ambient.data.positive x).det_pos.ne'
  apply hi.injective
  ext1 Y
  rw [hi.self_apply_inverse,m_eq H d hx,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
    sharp_pair (H.ambient.data.positive x),F.shape_pair H.ambient.data.positive,covTwo_theta]
  rfl

theorem normal_eq (hx : x ∈ S) :
    F.vectorN g w Z x =
      (form (g x)).inverse (covOne (m x)) - form (g x) (W x) (W x) • α x + α₂ x := by
  have he : covOne (m x) = covTwo (T x) (N x) := by
    ext1 Y
    exact normalForm_apply F g w T x Y
  rw [Phase.vectorN,derivative_eq H d hx,B_apply H d,normal_Z H d hx,
    FirstNormal.W_orthogonal H d hx,mul_zero,zero_smul,add_zero,neg_smul,
    H.inverse.unit H.ambient.data.positive w hx,one_smul,he,sub_eq_add_neg]
  rfl

theorem normal_expansion (hx : x ∈ S) :
    F.vectorN g w Z x =
      (-2:ℝ) • sharp (g x) (D x) (W x) - F.shape g w x (Z x) -
        form (g x) (W x) (W x) • α x + α₂ x := by
  rw [normal_eq H d hx,m_sharp H d hx]

theorem fields (hfin : VectorTrace.K F g w Z T β (-w.val) ε < ⊤) :
    Fields F g w Z T β (-w.val) ε := by
  refine ⟨H.inverse.regular_Z H.ambient d,H.inverse.regular_T₂ H.ambient d,regular_B H d,
    symmetric H d,fun _ hz => (H.collar_normal d hz).2,?_,
    fun _ hz => tangent_eq H d hz,hfin⟩
  have he : (Z - fun _ => -w.val) = F.secondRemainder w g d := by
    funext y
    rw [Pi.sub_apply,sub_neg_eq_add,Phase.secondRemainder]
  rw [he]
  exact H.finite.timeZ w d

end Curvature.Initial.ForcedStrip.SecondNormal
