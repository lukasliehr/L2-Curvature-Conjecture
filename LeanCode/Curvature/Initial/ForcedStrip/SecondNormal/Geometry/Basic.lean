import Curvature.Initial.ForcedStrip.SecondLapse.Source.Basic
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise

/-!
# Graph fields for the second variation of the unit normal

Lemma 49.26 (`st:initial-angular:Z-bounds`). Both ambient
arguments remain fixed during variation. The two outer products
in the endomorphism use the acceleration and its first variation.
The normal row of the twice differentiated second form generally
has a nonzero normal entry.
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

def B (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  outer (g x) (F.Z w g d x) (F.alpha g w x) +
    (outer (g x) (F.W w g d x) (F.δα w g d 1 x) +
     outer (g x) (F.W w g d x) (F.δα w g d 1 x))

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

theorem B_apply (x Y : Ambient) :
    endo (β x) Y = form (g x) Y (Z x) • α x + (2 * form (g x) Y (W x)) • α₁ x := by
  have hs := H.ambient.data.metric_symm x
  unfold B
  rw [← endoL_apply,map_add,map_add,add_apply,add_apply,endoL_apply,endoL_apply,
    outer_apply,outer_apply,form_symm hs (Z x) Y,form_symm hs (W x) Y,two_mul,add_smul]

theorem regular_alpha (i : ℕ) : Regular S (F.δα w g d i) :=
  (H.inverse.joint_alpha H.ambient).variation H.inverse d i

theorem regular_outer {U V : Ambient → Ambient} (hu : Regular S U) (hv : Regular S V) :
    Regular S (fun y => outer (g y) (U y) (V y)) :=
  (regular_prod (((H.ambient.joint_form F).restrict w).apply hu) hv).post
    (φ := fun z => FirstNormal.endoArray (z.1.smulRight z.2)) (by fun_prop)

theorem regular_B : Regular S β := by
  have ht := regular_outer H (H.inverse.regular_Z H.ambient d)
    ((H.inverse.joint_alpha H.ambient).restrict w)
  have hu := regular_outer H (H.inverse.regular_W H.ambient d) (regular_alpha H d 1)
  exact (regular_prod ht hu).post (φ := fun z => z.1 + (z.2 + z.2)) (by fun_prop)

theorem symmetric (x : Ambient) (hx : x ∈ S) (Y V : Ambient) :
    covTwo (T x) Y V = covTwo (T x) V Y := by
  have hc := ((H.inverse.regular_T₂ H.ambient d).post covTwoL.contDiff).smooth.continuousOn
  refine closed_eq ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const)
    ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const) ?_ hx
  intro z hz
  change covTwo (T z) Y V = covTwo (T z) V Y
  rw [SecondLapse.T₂_apply H d hz,SecondLapse.T₂_apply H d hz,(H.theta_variation_symm d hz Y V).2]

theorem m_eq (hx : x ∈ S) (Y : Ambient) :
    covOne (m x) Y = -2 * covTwo (D x) (W x) Y - covTwo (θ x) (Z x) Y := by
  have hm := regular_normalForm H (H.inverse.regular_T₂ H.ambient d)
  have hw := H.inverse.regular_W H.ambient d
  have hz := H.inverse.regular_Z H.ambient d
  have ht := (H.inverse.joint_thetaArray H.ambient).restrict w
  have h₀ := (hm.post covOneL.contDiff).smooth.continuousOn
  have h₁ := (((H.inverse.regular_T₁ H.ambient d).post covTwoL.contDiff).apply hw).smooth.continuousOn
  have h₂ := ((ht.post covTwoL.contDiff).apply hz).smooth.continuousOn
  refine closed_eq (h₀.clm_apply continuousOn_const)
    ((continuousOn_const.mul (h₁.clm_apply continuousOn_const)).sub
      (h₂.clm_apply continuousOn_const)) ?_ hx
  intro y hy
  change covOne (m y) Y = -2 * covTwo (D y) (W y) Y - covTwo (θ y) (Z y) Y
  rw [normalForm_apply,SecondLapse.T₂_apply H d hy,(H.normal_slots d hy Y).2,
    FirstNormal.T_apply H d hy,covTwo_theta]
  rfl

theorem normal_entry (hx : x ∈ S) :
    covOne (m x) (N x) = 2 * F.theta g w x (W x) (W x) := by
  have he := FirstNormal.m_eq H d hx (W x)
  rw [normalForm_apply,covTwo_theta,Phase.thetaForm_apply] at he
  rw [m_eq H d hx,FirstNormal.symmetric H d x hx (W x) (N x),he,covTwo_theta,
    Phase.thetaForm_apply,(F.theta_normal H.ambient.data.positive w H.inverse hx (Z x)).2]
  ring

theorem h_eq (hx : x ∈ S) :
    VectorTrace.trace g T x = -v₂ x + 2 * form (k x) (W x) (W x) +
      2 * form (k x) (N x) (Z x) := by
  have ht := (regular_trace H (H.inverse.regular_T₂ H.ambient d)).smooth.continuousOn
  have hw := (H.inverse.regular_W H.ambient d).smooth.continuousOn
  have hz := (H.inverse.regular_Z H.ambient d).smooth.continuousOn
  have hv := (H.inverse.regular_secondLapse H.ambient d).smooth.continuousOn
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.continuousOn
  have hk := (contDiffOn_univ.mp
    (RicciCoordinates.field_regular H.ambient.data.tensor.contDiffOn)).continuous.continuousOn
    (s := S)
  refine closed_eq ht ((hv.neg.add (continuousOn_const.mul
    ((hk.clm_apply hw).clm_apply hw))).add (continuousOn_const.mul
      ((hk.clm_apply hn).clm_apply hz))) ?_ hx
  intro y hy
  change VectorTrace.trace g T y = -v₂ y + 2 * form (k y) (W y) (W y) +
    2 * form (k y) (N y) (Z y)
  rw [← (H.normalize_mean d hy).2,VectorTrace.trace]
  simp_rw [SecondLapse.T₂_apply H d hy]
  exact (Jet.sum fun i => H.theta_jet d hy (frame (g y) i) (frame (g y) i)).eq
    (H.mean_jet d hy) .rfl |>.2

end Curvature.Initial.ForcedStrip.SecondNormal
