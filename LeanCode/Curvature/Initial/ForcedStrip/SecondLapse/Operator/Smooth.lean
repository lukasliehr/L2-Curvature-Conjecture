import Curvature.Initial.ForcedStrip.SecondLapse.Operator.Basic

/-!
# Smooth coefficient variations through the two caps

For `st:initial-angular:second-A` use the smooth Cartesian formulas
for each input to a negative half-order lapse multiplier.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open Norms (timeSup leafH leafLp stripSup stripLp mixedH mixedLp magnitude)
open Low (vectorSize)
open LapseMultipliers (reciprocal)
open Forcing (MixedEstimate)
open VectorTrace.Elliptic (form_le)
open VectorTrace (regular_dP regular_prod)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {x : Ambient} {f : Ambient → ℝ} {V : Ambient → Ambient} {d : Direction w}
  (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
  (hfirst : First.Output F g w d ε C₁) (hM : Size F g w d M)

include H

namespace Operator
open VectorTrace (covTwoL)
open VectorTrace.Elliptic (covTwo_theta)

omit H in
theorem action_smooth (hf : Regular (F.S w) f) (hV : Regular (F.S w) V) :
    ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ f (F.S w) x (V x)) (F.S w) :=
  ((hf.differential (F.unique w)).apply hV).smooth

theorem hessian_smooth {Y : Ambient → Ambient} (hY : Regular (F.S w) Y)
    (hV : Regular (F.S w) V) :
    ContDiffOn ℝ ∞ (fun x => F.hessian g w (F.a g w) x (Y x) (V x)) (F.S w) := by
  have hd := Forcing.Joint.smooth_D H ((H.inverse.joint_grad_a H.ambient).restrict w).smooth
    hY.smooth
  exact (((H.ambient.joint_form F).restrict w).smooth.clm_apply hd).clm_apply hV.smooth

variable (d : Direction w)
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "a" => F.a g w
local notation "p" => F.dP g w (F.a g w)
local notation "v" => F.v w g d
local notation "b" => F.secondLapse w g d
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "E" => F.laplaceP g w (F.a g w)
local notation "θ" => F.thetaArray g w
local notation "H₁" => F.H₁ w g d
local notation "H₂" => F.H₂ w g d
local notation "Dₙ" => F.nScalar g w
local notation "Dₓ" => fderivWithin ℝ
local notation "S" => F.S w
local notation "Δ" => F.laplaceP g w

theorem theta_smooth (hf : Regular S f) :
    ContDiffOn ℝ ∞ (fun x => F.theta g w x (W x) (F.dP g w f x)) S := by
  have ht := ((H.inverse.joint_thetaArray H.ambient).restrict w).post covTwoL.contDiff
  refine (((ht.apply (H.inverse.regular_W H.ambient d)).apply (regular_dP H hf)).smooth).congr ?_
  intro x _
  rw [VectorTrace.covTwoL_apply,covTwo_theta]
  rfl

theorem firstLower_smooth (hf : Regular S f) :
    ContDiffOn ℝ ∞ (firstLower F g w d f) S := by
  have hm := ((H.inverse.joint_H H.ambient).restrict w).smooth
  have hh := (Forcing.First.H₁_regular H d).smooth
  have hn := (H.inverse.regular_nScalar H.ambient hf).smooth
  have hw := H.inverse.regular_W H.ambient d
  exact ((contDiffOn_const.mul (theta_smooth H d hf)).sub (hh.mul hn)).sub
    (hm.mul (action_smooth hf hw))

theorem firstC_smooth (hf : Regular S f) :
    ContDiffOn ℝ ∞ (firstC F g w d f) S :=
  (contDiffOn_const.mul (action_smooth (H.inverse.regular_nScalar H.ambient hf)
    (H.inverse.regular_W H.ambient d))).add (firstLower_smooth H d hf)

theorem secondC_smooth :
    ContDiffOn ℝ ∞ (secondC F g w d) S := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have hz := H.inverse.regular_Z H.ambient d
  have hm := ((H.inverse.joint_H H.ambient).restrict w).smooth
  have h₁ := (Forcing.First.H₁_regular H d).smooth
  have h₂ : Regular S H₂ := (H.inverse.joint_H H.ambient).variation H.inverse d 2
  have hq := ((H.inverse.joint_q H.ambient).restrict w).smooth
  exact ((((contDiffOn_const.mul (hessian_smooth H hw hw)).sub
    (contDiffOn_const.mul (hessian_smooth H hn hz))).sub (h₂.smooth.mul hq)).sub
    ((contDiffOn_const.mul h₁).mul (action_smooth ha hw))).sub
      (hm.mul (action_smooth ha hz))

end Operator

open Operator

theorem operator_smooth (d : Direction w) : ContDiffOn ℝ ∞ (operator F g w d) (F.S w) := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hv := H.inverse.regular_v H.ambient d
  have hw := H.inverse.regular_W H.ambient d
  have hz := H.inverse.regular_Z H.ambient d
  have hb := (H.inverse.regular_secondLapse H.ambient d).smooth
  have hi := Forcing.Joint.smooth_inv H w
  have he := Forcing.laplace_smooth H ha
  have h₁ := ((contDiffOn_const (c := (2:ℝ))).mul (action_smooth hv hw)).neg.sub
    (action_smooth ha hz)
  have h₂ := (h₁.sub ((contDiffOn_const (c := (2:ℝ))).mul
    ((hi.pow 2).mul (hv.smooth.mul (Forcing.laplace_smooth H hv))))).sub
      ((hi.pow 2).mul (hb.mul he))
  exact (((h₂.add (contDiffOn_const.mul ((hi.pow 3).mul
    (hv.smooth.mul (hv.smooth.mul he))))).add
      (contDiffOn_const.mul (hi.mul (firstC_smooth H d hv)))).sub
      (contDiffOn_const.mul ((hi.pow 2).mul (hv.smooth.mul (firstC_smooth H d ha))))).add
        (hi.mul (secondC_smooth H d))

end Curvature.Initial.ForcedStrip.SecondLapse
