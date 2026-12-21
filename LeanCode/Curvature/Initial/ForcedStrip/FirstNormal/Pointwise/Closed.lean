import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Basic

/-!
# Tangential and normal derivatives through both caps

Lemma 49.22 (`st:initial-angular:W-bounds`). Project each fixed
Cartesian test before extending the tangent identity by continuity.
This ensures that the identity is tested on tangent arguments on
every nearby leaf.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open Sobolev (sum_coord_axis axis)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "v₁" => F.v w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "p" => F.dP g w (F.a g w)
local notation "L" => F.leafFrame g w
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


include H

theorem W_orthogonal (hx : x ∈ F.S w) : form (g x) (N x) (W x) = 0 := by
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  exact closed_eq ((((H.ambient.joint_form F).restrict w).apply hn).apply hw).smooth.continuousOn
    continuousOn_const (fun _ hz => (H.normalize_normal d hz).1) hx

theorem W_tangent (hx : x ∈ F.S w) : F.du w x (W x) = 0 := by
  have hh := W_orthogonal H d hx
  rw [Phase.N,map_smul,smul_apply,smul_eq_mul,H.inverse.musical H.ambient.data.positive w hx] at hh
  exact (mul_eq_zero.mp hh).resolve_left (H.inverse.a_pos H.ambient.data.positive w hx).ne'

theorem W_lapse (hx : x ∈ F.S w) :
    fderivWithin ℝ a (F.S w) x (W x) = form (g x) (W x) (p x) := by
  rw [form_symm (H.ambient.data.metric_symm x),Phase.dP,F.projection_adjoint H.ambient.data.positive,
    F.projection_fixed w H.ambient.data.positive H.inverse hx _ (W_tangent H d hx),
    F.scalar_musical H.ambient.data.positive]

theorem shape_eq (x Y : Ambient) :
    F.shape g w x Y = sharp (g x) (θ x) Y := by
  apply (RicciCoordinates.form_invertible (H.ambient.data.positive x).det_pos.ne').injective
  ext1 Z
  rw [F.shape_pair H.ambient.data.positive,sharp_pair (H.ambient.data.positive x),covTwo_theta]
  rfl

theorem normal_eq (hx : x ∈ F.S w) :
    F.vectorN g w W x =
      -F.shape g w x (W x) - (a x)⁻¹ • F.dP g w v₁ x +
      ((a x)⁻¹ * F.q g w x) • W x +
      ((a x)⁻¹ * form (g x) (W x) (p x)) • N x +
      ((a x)⁻¹ ^ 2 * v₁ x) • p x := by
  have hw := H.inverse.regular_W H.ambient d
  have hv := H.inverse.regular_v H.ambient d
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.continuousOn
  have ht := (H.inverse.joint_thetaArray H.ambient).restrict w
  have hp := ((H.inverse.joint_dP_a H.ambient).restrict w).smooth.continuousOn
  have hi := ((H.inverse.joint_a H.ambient).restrict w).smooth.continuousOn.inv₀
    (fun z hz => (H.inverse.a_pos H.ambient.data.positive w hz).ne')
  have hq := ((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn
  have h₁ : ContinuousOn (fun z => F.shape g w z (W z)) (F.S w) := by
    simp_rw [shape_eq (w := w) H]
    exact (((H.ambient.joint_inverse F).restrict w).apply
      ((ht.post covTwoL.contDiff).apply hw)).smooth.continuousOn
  have h₂ := (((H.ambient.joint_form F).restrict w).apply hw).smooth.continuousOn.clm_apply hp
  have hu : ContinuousOn (F.vectorN g w W) (F.S w) :=
    (smooth_vectorDCLM H hw).continuousOn.clm_apply hn
  refine closed_eq hu ((((h₁.neg.sub (hi.smul (regular_dP H hv).smooth.continuousOn)).add
    ((hi.mul hq).smul hw.smooth.continuousOn)).add ((hi.mul h₂).smul hn)).add
      (((hi.pow 2).mul hv.smooth.continuousOn).smul hp)) ?_ hx
  intro z hz
  have he := (H.normal_first d hz).2
  rw [W_lapse H d hz.1] at he
  exact he

theorem tangent_eq (hx : x ∈ F.S w) (Y : Ambient) (hY : F.du w x Y = 0) :
    F.vectorD g w W x Y = sharp (g x) (T x) Y + endo (B F g w d x) Y := by
  have hp := H.ambient.data.positive
  let Z := fun z => F.projection g w z Y
  have hz : Regular (F.S w) Z := (H.inverse.joint_projection H.ambient Y).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have ht := H.inverse.regular_T₁ H.ambient d
  have hs : ContinuousOn (fun z => sharp (g z) (T z) (Z z)) (F.S w) :=
    (((H.ambient.joint_inverse F).restrict w).apply ((ht.post covTwoL.contDiff).apply hz)).smooth.continuousOn
  have hb := (((regular_B H d).post endoL.contDiff).apply hz).smooth.continuousOn
  have hd : ContinuousOn (fun z => F.vectorD g w W z (Z z)) (F.S w) :=
    (smooth_vectorDCLM H hw).continuousOn.clm_apply hz.smooth.continuousOn
  have he : Z x = Y := F.projection_fixed w hp H.inverse hx Y hY
  rw [← he]
  refine closed_eq hd (hs.add hb) ?_ hx
  intro z hm
  have hu : F.δshape w g d 1 z (Z z) = sharp (g z) (T z) (Z z) := by
    apply (RicciCoordinates.form_invertible (hp z).det_pos.ne').injective
    ext1 V
    rw [(H.shape_variation_pair d hm (Z z) V).1,sharp_pair (hp z),T_apply H d hm]
  have h := (H.tangent_derivative_map d hm (Z z)
    (F.projected_unit hp w z Y (H.inverse.unit hp w hm.1))).1
  change F.vectorD g w W z (Z z) = sharp (g z) (T z) (Z z) + endo (B F g w d z) (Z z)
  rw [h,hu,B_apply,form_symm (H.ambient.data.metric_symm z)]

/-- Only finiteness of the analytic right side is needed in addition
to the strip data for the joint graph estimate. -/
theorem fields (hfin : VectorTrace.K F g w W T (B F g w d) d.e ε < ⊤) :
    Fields F g w W T (B F g w d) d.e ε :=
  ⟨H.inverse.regular_W H.ambient d,H.inverse.regular_T₁ H.ambient d,regular_B H d,
    symmetric H d,fun _ hz => (H.collar_normal d hz).1,H.finite.timeW w d,
    fun _ hz => tangent_eq H d hz,hfin⟩

theorem M₁_one : 1 ≤ F.M₁ w g d := by
  let z := (-3 / 2 : ℝ) • w.val
  have hz : z ∈ collar w := by
    change ⟪(-3 / 2 : ℝ) • w.val,w.val⟫ ∈ Ioo (-2:ℝ) (-1)
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
    norm_num
  have he : length (g z) (W z) = 1 := by
    rw [(H.collar_normal d hz).1,H.collar_metric hz,length,Parabolic.Graph.form_one,
      real_inner_self_eq_norm_sq,d.unit,one_pow,Real.sqrt_one]
  rw [Phase.M₁,Norms.stripSup]
  exact le_iSup_of_le z (le_iSup_of_le (F.collar_inverse w hz).1.1 (by simp [he]))

end Curvature.Initial.ForcedStrip.FirstNormal
