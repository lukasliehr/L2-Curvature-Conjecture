import Curvature.Initial.ForcedStrip.Forcing.First.Strong

/-!
# First forcing through the endpoint leaves

Lemma `st:initial-angular:r-forcing`. Identify the varying terms
on the interior and pass the coordinate contractions to the two
faces by continuity. This also fixes the actual boundary values of P.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing.First
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times frame length dV ricciLength)
open Norms (timeMeasure timeLp leafH mixedH leafLp stripLp mixedLp magnitude stripSup)
open FirstNormal.Bulk (Estimate W_continuous p_continuous k_four dN_four full_tensor regular_k)
open VectorTrace (covTwo)
open VectorTrace.Elliptic (covTwo_theta)
open VectorTrace.Elliptic (leaf_length normal_length covTwo_le linear_le form_le)
open FirstNormal (vector_direction_le tensor_direction_le)
open Low (vectorSize kArray)
set_option maxHeartbeats 610000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hs : CL*ε ≤ 1/2) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "G" => F.gradScalar g w a
local notation "p" => F.dP g w a
local notation "v" => F.v w g d
local notation "q" => F.q g w
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "E" => F.laplaceP g w a
local notation "C" => ENNReal.ofReal CL
local notation "M" => F.M₁ w g d
local notation "Z" => F.A₁ w g d
local notation "Y" => F.firstThetaSize w g d
local notation "B" => (M + Z + Y)
local notation "δ" => ENNReal.ofReal ε

include H

theorem delta_closed (hx : x ∈ F.S w) (u z : Ambient) :
    F.δtheta w g d 1 x u z = covTwo (T x) u z := by
  have hh := ((H.inverse.joint_theta H.ambient u z).variation H.inverse d 1).smooth.continuousOn
  have ht := ((H.inverse.regular_T₁ H.ambient d).post VectorTrace.covTwoL.contDiff).smooth.continuousOn
  exact FirstNormal.closed_eq (F := F) (w := w) (x := x)
    (A := fun y => F.δtheta w g d 1 y u z) (D := fun y => covTwo (T y) u z)
    hh ((ht.clm_apply continuousOn_const).clm_apply continuousOn_const)
    (fun _ hy => (FirstNormal.T_apply H d hy u z).symm) hx

theorem H₁_regular : Regular (F.S w) (F.H₁ w g d) :=
  (H.inverse.joint_H H.ambient).variation H.inverse d 1

theorem H₁_eq (hx : x ∈ F.S w) : F.H₁ w g d x = VectorTrace.trace g T x := by
  refine FirstNormal.closed_eq (H₁_regular H d).smooth.continuousOn
    (VectorTrace.regular_trace H (H.inverse.regular_T₁ H.ambient d)).smooth.continuousOn ?_ hx
  intro z hz
  rw [FirstNormal.h_eq H d hz.1]
  exact (H.normalize_mean d hz).1

theorem pair_continuous : ContinuousOn
    (Phase.pairTwo g (F.theta g w) (F.δtheta w g d 1)) (F.S w) := by
  have ht := ((H.inverse.regular_T₁ H.ambient d).post VectorTrace.covTwoL.contDiff).smooth.continuousOn
  have hb := (((H.inverse.joint_thetaArray H.ambient).restrict w).post
    VectorTrace.covTwoL.contDiff).smooth.continuousOn
  have he (i) := (LapseMultipliers.frame_continuous H i).continuousOn (s := F.S w)
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ =>
      ((hb.clm_apply (he i)).clm_apply (he j)).mul
      ((ht.clm_apply (he i)).clm_apply (he j))).congr ?_
  intro y hy
  simp only [Pi.mul_apply,Phase.pairTwo,delta_closed H d hy,VectorTrace.covTwoL_apply,covTwo_theta,Phase.thetaForm_apply]

theorem inv_continuous (w : Sphere) : ContinuousOn (fun y => (F.a g w y)⁻¹) (F.S w) :=
  ((H.inverse.joint_a H.ambient).restrict w).smooth.continuousOn.inv₀
    (fun _ hy => (H.inverse.a_pos H.ambient.data.positive w hy).ne')

theorem P_continuous : ContinuousOn (P F g k w d) (F.S w) := by
  have hw := H.inverse.regular_W H.ambient d
  have hc := hw.smooth.continuousOn
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.continuousOn
  have hp := ((H.inverse.joint_dP_a H.ambient).restrict w).smooth.continuousOn
  have hg := ((H.ambient.joint_form F).restrict w).smooth.continuousOn
  have hk := (contDiffOn_univ.mp (RicciCoordinates.field_regular H.ambient.data.tensor.contDiffOn)).continuous.continuousOn
    (s := F.S w)
  have hθ : ContinuousOn (fun y => F.theta g w y (W y) (p y)) (F.S w) := by
    have hu := (((H.inverse.joint_thetaArray H.ambient).restrict w).post
      VectorTrace.covTwoL.contDiff).smooth.continuousOn
    refine ((hu.clm_apply hc).clm_apply hp).congr ?_
    intro _ _
    simp only [VectorTrace.covTwoL_apply,covTwo_theta,Phase.thetaForm_apply]
  have hh : ContinuousOn (h F g w d) (F.S w) := (hg.clm_apply hc).clm_apply hp
  have hi := inv_continuous H w
  have hm := ((H.inverse.joint_H H.ambient).restrict w).smooth.continuousOn
  have hq := ((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn
  have hal := ((H.inverse.joint_alpha H.ambient).restrict w).smooth.continuousOn
  have hd := LapseMultipliers.along_continuous H hw hn
  exact ((((((hh.neg.add ((continuousOn_const.mul hi).mul hθ)).sub
    ((hi.mul (H₁_regular H d).smooth.continuousOn).mul hq)).sub ((hi.mul hm).mul hh)).add
    (continuousOn_const.mul (pair_continuous H d))).add
    (continuousOn_const.mul ((hk.clm_apply hal).clm_apply hc))).add
    (continuousOn_const.mul ((hk.clm_apply hn).clm_apply hd)))

theorem L_continuous {u : Ambient → ℝ} (hu : Regular (F.S w) u) :
    ContinuousOn (F.L g w u) (F.S w) :=
  (H.inverse.regular_nScalar H.ambient hu).smooth.continuousOn.sub
    ((inv_continuous H w).mul (laplace_continuous H hu))

def principal (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  ((F.a g w x)⁻¹)^2 * F.v w g d x * F.laplaceP g w (F.a g w) x

theorem principal_continuous : ContinuousOn (principal F g w d) (F.S w) :=
  (((inv_continuous H w).pow 2).mul (H.inverse.regular_v H.ambient d).smooth.continuousOn).mul
    (laplace_continuous H ((H.inverse.joint_a H.ambient).restrict w))

theorem L_eq (hx : x ∈ F.S w) :
    F.L g w v x = -principal F g w d x + J F g k w d x + P F g k w d x := by
  refine FirstNormal.closed_eq (L_continuous H (H.inverse.regular_v H.ambient d))
    (((principal_continuous H d).neg.add (J_smooth H d).continuousOn).add
      (P_continuous H d)) ?_ hx
  intro y hy
  change F.L g w v y = -principal F g w d y + _ + _
  rw [L_v H d hy,principal]
  ring

end Curvature.Initial.ForcedStrip.Forcing.First
