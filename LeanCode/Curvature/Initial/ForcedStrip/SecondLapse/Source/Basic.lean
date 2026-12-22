import Curvature.Initial.ForcedStrip.Forcing.Products.Pair
import Curvature.Initial.ForcedStrip.Forcing.First
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Caps

/-!
# Geometric source for the second variation

Lemma 49.25 (`st:initial-angular:second-A`). The angular derivatives
are taken in the open strip. Evaluate the expanded expressions on
the actual closed strip, so even the two boundary leaves have a
well-defined smooth restriction. The term pairing θ with its second
variation will use the lower spatial exponent.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)
open Continuity (times frame length ricciLength)
open VectorTrace (covTwo sharp)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup)
open Low (vectorSize kArray)
open VectorTrace.Elliptic (form_le covTwo_le normal_length covTwo_theta)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_continuous full_tensor regular_k)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "T" => F.T₁ w g d
local notation "T₂" => F.T₂ w g d
local notation "θ" => F.thetaArray g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "v₁" => F.v w g d
local notation "v₂" => F.secondLapse w g d
local notation "Dₙ" => F.nScalar g w
local notation "Dₓ" => fderivWithin ℝ

section
variable (F : Phase) (g k : Field) (w : Sphere) (d : Direction w) (x : Ambient)

def normalK :=
  Dₓ (F.kNN g k w) (F.S w) x (F.Z w g d x) +
    4 * Dₓ (F.kNW g k w d) (F.S w) x (F.W w g d x) +
    2 * F.nScalar g w (F.kWWNZ g k w d) x

def square :=
  2 * Forcing.Products.pair (g x) (F.T₁ w g d x) (F.T₁ w g d x)

def interaction :=
  2 * Forcing.Products.pair (g x) (F.thetaArray g w x) (F.T₂ w g d x)

def curvature :=
  2 * Chart.ricci (field g) x (F.W w g d x) (F.W w g d x) +
  2 * Chart.ricci (field g) x (F.N g w x) (F.Z w g d x)

/-- Closed-strip representative of δ²S. -/
def source :=
  square F g w d x + interaction F g w d x + normalK F g k w d x + curvature F g w d x

end

include H

theorem T₂_apply (hx : x ∈ F.inside w) (u z : Ambient) :
    covTwo (T₂ x) u z = F.δtheta w g d 2 x u z := by
  let eval := (ContinuousLinearMap.apply ℝ ℝ z).comp
    ((ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) u).comp VectorTrace.covTwoL)
  have he := ((H.inverse.joint_thetaArray H.ambient).jet d H.inverse hx).linear eval
  refine (he.eq (H.theta_jet d hx u z) ?_).2
  refine .of_forall fun t => ?_
  change covTwo (F.thetaArray g (d.arc t) x) u z = _
  rw [covTwo_theta]
  rfl

theorem normalK_eq (hx : x ∈ F.inside w) :
    F.δnormalK g k w d 2 x = normalK F g k w d x :=
  H.second_normalK d hx

theorem source_eq (hx : x ∈ F.inside w) :
    F.δsource g k w d 2 x = source F g k w d x := by
  rw [H.second_source d hx,normalK_eq H d hx,source,square,interaction,curvature,
    Forcing.Products.pair_frame (H.ambient.data.positive x),
    Forcing.Products.pair_frame (H.ambient.data.positive x)]
  simp only [FirstNormal.T_apply H d hx,T₂_apply H d hx,covTwo_theta,Phase.thetaForm_apply,
    Phase.pairTwo,add_assoc]

theorem Fw_eq (hx : x ∈ F.inside w) :
    F.Fw w g k d x = source F g k w d x - 2 * F.L₁ w g d v₁ x - F.L₂ w g d a x := by
  rw [Phase.Fw,source_eq H d hx]

theorem square_smooth : ContDiffOn ℝ ∞ (square F g w d) (F.S w) := by
  have ht := H.inverse.regular_T₁ H.ambient d
  have he := (VectorTrace.regular_trace H
    (Forcing.Products.regular_partial H ht ht)).smooth
  simp_rw [funext (Forcing.Products.pair_trace g T T)] at he
  exact contDiffOn_const.mul he

theorem interaction_smooth : ContDiffOn ℝ ∞ (interaction F g w d) (F.S w) := by
  have ht := H.inverse.regular_T₂ H.ambient d
  have hu := (H.inverse.joint_thetaArray H.ambient).restrict w
  have he := (VectorTrace.regular_trace H
    (Forcing.Products.regular_partial H hu ht)).smooth
  rw [funext (Forcing.Products.pair_trace g θ T₂)] at he
  exact contDiffOn_const.mul he

theorem normalK_smooth : ContDiffOn ℝ ∞ (normalK F g k w d) (F.S w) := by
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have hz := H.inverse.regular_Z H.ambient d
  have hk := (regular_k H w).post VectorTrace.covTwoL.contDiff
  have hv : Regular (F.S w) (F.kNW g k w d) := (hk.apply hn).apply hw
  have hu := (((H.joint_kNN.restrict w).differential (F.unique w)).apply hz).smooth
  have h₁ := ((hv.differential (F.unique w)).apply hw).smooth
  have h₂ : ContDiffOn ℝ ∞ (F.kWWNZ g k w d) (F.S w) :=
    ((hk.apply hw).apply hw).smooth.add ((hk.apply hn).apply hz).smooth
  exact (hu.add (contDiffOn_const.mul h₁)).add
    (contDiffOn_const.mul (Forcing.Joint.smooth_n H h₂))

theorem curvature_smooth : ContDiffOn ℝ ∞ (curvature F g w d) (F.S w) := by
  have hr := (Local.of_radius H.ambient.data).patch.chart.smooth_ricci.mono (subset_univ (F.S w))
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth
  have hw := (H.inverse.regular_W H.ambient d).smooth
  have hz := (H.inverse.regular_Z H.ambient d).smooth
  exact (contDiffOn_const.mul ((hr.clm_apply hw).clm_apply hw)).add
    (contDiffOn_const.mul ((hr.clm_apply hn).clm_apply hz))

theorem source_smooth : ContDiffOn ℝ ∞ (source F g k w d) (F.S w) :=
  (((square_smooth H d).add (interaction_smooth H d)).add
    (normalK_smooth H d)).add (curvature_smooth H d)

end Curvature.Initial.ForcedStrip.SecondLapse
