import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Metric

/-!
# Differentiating the trace and the normal slot

Lemma 49.22 (`st:initial-angular:W-bounds`). Differentiate the
simplified identities on the closed strip. The product rules below
use the full ambient covariant derivative and apply on both caps.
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


theorem covTwo_product {A : Ambient → AmbientTensor 0 2} {U V : Ambient → Ambient}
    (hA : Regular (F.S w) A) (hU : Regular (F.S w) U) (hV : Regular (F.S w) V)
    (hx : x ∈ F.S w) (g : Field) (Y : Ambient) :
    fderivWithin ℝ (fun z => covTwo (A z) (U z) (V z)) (F.S w) x Y =
      covTwo (F.tensorD g w A x Y) (U x) (V x) +
        covTwo (A x) (F.vectorD g w U x Y) (V x) +
        covTwo (A x) (U x) (F.vectorD g w V x Y) := by
  have ha := covTwoL.hasFDerivAt.comp_hasFDerivWithinAt x
    (hA.smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hu := (hU.smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hv := (hV.smooth.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have he := DFunLike.congr_fun (((ha.clm_apply hu).clm_apply hv).fderivWithin
    (F.unique w x hx)) Y
  simp only [Function.comp_apply,covTwoL_apply,ContinuousLinearMap.comp_apply,add_apply,
    ContinuousLinearMap.flip_apply] at he
  rw [covTwo_tensorD,Phase.vectorD,Phase.vectorD,map_add,map_add,add_apply]
  linear_combination he

include H

theorem h_derivative (hx : x ∈ F.S w) (Y : Ambient) :
    fderivWithin ℝ (VectorTrace.trace g T) (F.S w) x Y =
      -fderivWithin ℝ v₁ (F.S w) x Y +
      2 * (covTwo (F.tensorD g w (kArray k) x Y) (N x) (W x) +
        covTwo (kArray k x) (F.vectorD g w N x Y) (W x) +
        covTwo (kArray k x) (N x) (F.vectorD g w W x Y)) := by
  let K := kArray k
  let A := fun z => covTwo (K z) (N z) (W z)
  have hk : Regular (F.S w) K := (JointRegular.fixed (F := F) (smooth_kArray H)).restrict w
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have hv := (H.inverse.regular_v H.ambient d).smooth.differentiableOn (by simp) x hx
  have hA : Regular (F.S w) A := ((hk.post covTwoL.contDiff).apply hn).apply hw
  have h := hA.smooth.differentiableOn (by simp) x hx
  have hh : EqOn (VectorTrace.trace g T) (-v₁ + ((2:ℝ) • A)) (F.S w) := fun _ hz => h_eq H d hz
  have he := fderivWithin_congr (𝕜 := ℝ) hh (hh hx)
  rw [he,fderivWithin_add (F.unique w x hx) hv.neg (h.const_smul (2:ℝ)),
    fderivWithin_neg (F.unique w x hx),fderivWithin_const_smul_field _ (F.unique w x hx),
    add_apply,neg_apply,smul_apply,smul_eq_mul]
  exact congrArg (fun z => -fderivWithin ℝ v₁ (F.S w) x Y + 2 * z)
    (covTwo_product hk hn hw hx g Y)

theorem m_derivative (hx : x ∈ F.S w) (Y Z : Ambient) :
    covOne (F.tensorD g w (normalForm F g w T) x Y) Z =
      -covTwo (F.tensorD g w θ x Y) (W x) Z -
        covTwo (θ x) (F.vectorD g w W x Y) Z := by
  let m := normalForm F g w T
  have hm : Regular (F.S w) m := regular_normalForm H (H.inverse.regular_T₁ H.ambient d)
  let eval := (ContinuousLinearMap.apply ℝ ℝ Z).comp covOneL
  have hd := (eval.hasFDerivAt.comp_hasFDerivWithinAt x
    (hm.smooth.differentiableOn (by simp) x hx).hasFDerivWithinAt).fderivWithin (F.unique w x hx)
  have he : EqOn (eval ∘ m) (-(fun z => covTwo (θ z) (W z) Z)) (F.S w) :=
    fun _ hz => m_eq H d hz Z
  have hθ := (H.inverse.joint_thetaArray H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have hz := (JointRegular.constant (F := F) Z).restrict w
  have hh := DFunLike.congr_fun (fderivWithin_congr (𝕜 := ℝ) he (he hx)) Y
  have hc : F.vectorD g w (fun _ => Z) x Y = Chart.christoffel (field g) x Y Z := by
    simp [Phase.vectorD]
  rw [hd,fderivWithin_neg (F.unique w x hx),neg_apply,covTwo_product hθ hw hz hx g,
    hc] at hh
  change covOne (fderivWithin ℝ m (F.S w) x Y) Z = _ at hh
  rw [covOne_tensorD,m_eq H d hx]
  unfold m at hh
  linear_combination hh

end Curvature.Initial.ForcedStrip.FirstNormal
