import Curvature.Initial.ForcedStrip.Angular
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic
import Curvature.Initial.ForcedStrip.VectorTrace.Regular

/-!
# Geometric fields for the first angular normal

For Lemma 49.22 (`st:initial-angular:W-bounds`), differentiate the
Cartesian two-tensor on fixed arguments in the interior. Transfer
the symmetry and the two contractions to the closed strip by density.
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


def endoArray : (Ambient →L[ℝ] Ambient) →L[ℝ] AmbientTensor 1 1 :=
  LinearMap.toContinuousLinearMap {
    toFun A := WithLp.toLp 2 fun I => A (axis (I.2 0)) (I.1 0)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem endoArray_apply (A : Ambient →L[ℝ] Ambient) : endo (endoArray A) = A := by
  ext1 u
  rw [← sum_coord_axis u,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul]
  apply congrArg (_ • ·)
  exact PiLp.ext fun j => endo_axis _ _ _

def B (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient) : AmbientTensor 1 1 :=
  endoArray ((form (g x) (F.W w g d x)).smulRight (F.alpha g w x))

theorem B_apply (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x Y : Ambient) :
    endo (B F g w d x) Y = form (g x) (F.W w g d x) Y • F.alpha g w x := by
  rw [B,endoArray_apply,ContinuousLinearMap.smulRight_apply]

theorem closed_eq {E : Type*} [TopologicalSpace E] [T2Space E]
    {A D : Ambient → E} (hA : ContinuousOn A (F.S w)) (hD : ContinuousOn D (F.S w))
    (h : ∀ x ∈ F.inside w, A x = D x) (hx : x ∈ F.S w) : A x = D x :=
  Set.EqOn.of_subset_closure (show EqOn A D (F.inside w) from fun _ => h _)
    hA hD (fun _ hz => hz.1) (F.inside_dense w) hx

include H

theorem regular_B : Regular (F.S w) (B F g w d) := by
  have hw := H.inverse.regular_W H.ambient d
  have hh := ((H.ambient.joint_form F).restrict w).apply hw
  have ha := (H.inverse.joint_alpha H.ambient).restrict w
  exact (regular_prod hh ha).post
    (φ := fun z => endoArray (z.1.smulRight z.2)) (by fun_prop)

theorem T_apply (hx : x ∈ F.inside w) (Y Z : Ambient) :
    covTwo (T x) Y Z = F.δtheta w g d 1 x Y Z := by
  let eval := (ContinuousLinearMap.apply ℝ ℝ Z).comp
    ((ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) Y).comp covTwoL)
  have he := ((H.inverse.joint_thetaArray H.ambient).jet d H.inverse hx).linear eval
  refine (he.eq (H.theta_jet d hx Y Z) ?_).1
  refine .of_forall fun t => ?_
  change covTwo (F.thetaArray g (d.arc t) x) Y Z = _
  rw [covTwo_theta]
  rfl

theorem symmetric (x : Ambient) (hx : x ∈ F.S w) (Y Z : Ambient) :
    covTwo (T x) Y Z = covTwo (T x) Z Y := by
  have hc := ((H.inverse.regular_T₁ H.ambient d).post covTwoL.contDiff).smooth.continuousOn
  refine closed_eq ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const)
    ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const) ?_ hx
  intro z hz
  change covTwo (T z) Y Z = covTwo (T z) Z Y
  rw [T_apply H d hz,T_apply H d hz,(H.theta_variation_symm d hz Y Z).1]

theorem m_eq (hx : x ∈ F.S w) (Z : Ambient) :
    covOne (normalForm F g w T x) Z = -covTwo (θ x) (W x) Z := by
  have hw := H.inverse.regular_W H.ambient d
  have hm := regular_normalForm H (H.inverse.regular_T₁ H.ambient d)
  have ht := (H.inverse.joint_thetaArray H.ambient).restrict w
  have h₁ := (hm.post covOneL.contDiff).smooth.continuousOn
  have h₂ := ((ht.post covTwoL.contDiff).apply hw).smooth.continuousOn
  refine closed_eq (h₁.clm_apply continuousOn_const) (h₂.clm_apply continuousOn_const).neg ?_ hx
  intro z hz
  change covOne (normalForm F g w T z) Z = -covTwo (θ z) (W z) Z
  rw [normalForm_apply,T_apply H d hz,(H.normal_slots d hz Z).1,covTwo_theta]
  rfl

theorem h_eq (hx : x ∈ F.S w) :
    VectorTrace.trace g T x = -v₁ x + 2 * form (k x) (N x) (W x) := by
  have ht := (regular_trace H (H.inverse.regular_T₁ H.ambient d)).smooth.continuousOn
  have hw := (H.inverse.regular_W H.ambient d).smooth.continuousOn
  have hv := (H.inverse.regular_v H.ambient d).smooth.continuousOn
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.continuousOn
  have hk := (contDiffOn_univ.mp
    (RicciCoordinates.field_regular H.ambient.data.tensor.contDiffOn)).continuous.continuousOn
    (s := F.S w)
  refine closed_eq ht (hv.neg.add (continuousOn_const.mul
    ((hk.clm_apply hn).clm_apply hw))) ?_ hx
  intro z hz
  change VectorTrace.trace g T z = -v₁ z + 2 * form (k z) (N z) (W z)
  rw [← (H.normalize_mean d hz).1,VectorTrace.trace]
  simp_rw [T_apply H d hz]
  have he := (Jet.sum (fun i => H.theta_jet d hz (frame (g z) i) (frame (g z) i))).eq
    (H.mean_jet d hz) .rfl
  exact he.1

end Curvature.Initial.ForcedStrip.FirstNormal
