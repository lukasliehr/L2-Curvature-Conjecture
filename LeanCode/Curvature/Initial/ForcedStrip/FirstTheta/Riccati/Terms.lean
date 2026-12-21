import Curvature.Initial.ForcedStrip.LapseVariation
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.First
import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Tensor

/-!
# Moving arguments in the projected Riccati equation

Lemma 49.23 (`st:initial-angular:first-T`). X and Y are held fixed
during variation. The projection velocity is evaluated at the base
angle for an input tangent there. The two rθ terms cancel before
any absolute values are taken.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta.Riccati
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo covTwoL covTwo_tensorD)

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient)

local notation "N" => F.N g w x
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "W" => F.W w g d x
local notation "θ" => F.thetaArray g w
local notation "T" => F.T₁ w g d

def velocity (X : Ambient) := -(form (g x) X W) • N

local notation "δ" => velocity F g w d x

def normalError (X Y : Ambient) :=
  covTwo (F.tensorD g w θ x W) X Y +
    covTwo (F.tensorN g w θ x) (δ X) Y + covTwo (F.tensorN g w θ x) X (δ Y)

def hessianVariation (X Y : Ambient) :=
  F.hessianP g w v x X Y + F.hessian g w a x (δ X) Y + F.hessian g w a x X (δ Y) -
    (fderivWithin ℝ a (F.S w) x W * F.theta g w x X Y + F.q g w x * covTwo (T x) X Y)

def squareVariation (X Y : Ambient) :=
  form (g x) (F.δshape w g d 1 x X) (F.shape g w x Y) +
    form (g x) (F.shape g w x X) (F.δshape w g d 1 x Y)

def curvatureVariation (X Y : Ambient) :=
  Chart.curvatureValue (field g) x W X N Y +
    Chart.curvatureValue (field g) x N (δ X) N Y +
    Chart.curvatureValue (field g) x N X W Y +
    Chart.curvatureValue (field g) x N X N (δ Y)

variable {F g w d x} {τ : Types} {CL ε : ℝ} {k : Field}
    (H : Datum τ CL ε g k F) (d : Direction w) (hx : x ∈ F.inside w)
    {X Y : Ambient} (hX : F.du w x X = 0) (hY : F.du w x Y = 0)
local notation "ω" => d.arc
local notation "P" => F.projection g
local notation "G" => Chart.christoffel (field g) x
include H hx

theorem projection_jet (hX : F.du w x X = 0) :
    ∃ b, Jet (fun t => P (ω t) x X) X (velocity F g w d x X) b := by
  have hn := H.normal_jet d hx
  have ht := F.projected_unit H.ambient.data.positive w x X
    (H.inverse.unit H.ambient.data.positive w hx.1)
  rw [F.projection_fixed w H.ambient.data.positive H.inverse hx.1 X hX] at ht
  have hj := (Jet.const X).sub ((hn.linear (form (g x) X)).smul hn)
  rw [ht,zero_smul,zero_smul,sub_zero,add_zero,zero_sub,← neg_smul] at hj
  exact ⟨_,hj⟩

theorem square_deriv (X Y : Ambient) :
    HasDerivAt (fun t => F.thetaSq g (ω t) x X Y) (squareVariation F g w d x X Y) 0 :=
  ((H.shape_jet d hx X).bilinear (H.shape_jet d hx Y) (form (g x))).first

include hX hY

theorem curvature_deriv :
    HasDerivAt (fun t => Chart.curvatureValue (field g) x (F.N g (ω t) x)
        (P (ω t) x X) (F.N g (ω t) x) (P (ω t) x Y))
      (curvatureVariation F g w d x X Y) 0 := by
  obtain ⟨_,hx'⟩ := projection_jet H d hx hX
  obtain ⟨_,hy'⟩ := projection_jet H d hx hY
  have hn := H.normal_jet d hx
  have hr := ((hn.linear (Chart.curvatureOp (Chart.christoffel (field g)) x)).apply hx').apply hy'
  have he := (hr.bilinear hn (field g x)).first
  simp only [add_apply,map_add] at he
  unfold curvatureVariation Chart.curvatureValue
  refine he.congr_deriv ?_
  abel

theorem hessian_deriv :
    HasDerivAt (fun t =>
      F.hessian g (ω t) (F.a g (ω t)) x (P (ω t) x X) (P (ω t) x Y) -
        F.q g (ω t) x * F.theta g (ω t) x X Y)
      (hessianVariation F g w d x X Y) 0 := by
  obtain ⟨_,hx'⟩ := projection_jet H d hx hX
  obtain ⟨_,hy'⟩ := projection_jet H d hx hY
  have hh := ((H.hessian_lapse_jet d hx).apply hx').apply hy'
  have he := (hh.sub ((H.q_jet d hx).mul (H.theta_jet d hx X Y))).first
  rw [add_apply,H.hessian_tangent hx.1 (H.inverse.regular_v H.ambient d) hX hY,
    ← FirstNormal.T_apply H d hx,Phase.r] at he
  unfold hessianVariation
  refine he.congr_deriv ?_
  ring

theorem normal_deriv :
    HasDerivAt (fun t => covTwo (F.tensorN g (ω t) (F.thetaArray g (ω t)) x)
      (P (ω t) x X) (P (ω t) x Y))
      (covTwo (F.tensorN g w (F.T₁ w g d) x) X Y + normalError F g w d x X Y) 0 := by
  obtain ⟨_,hx'⟩ := projection_jet H d hx hX
  obtain ⟨_,hy'⟩ := projection_jet H d hx hY
  have hn := H.normal_jet d hx
  have ht := H.inverse.joint_thetaArray H.ambient
  have hc := (ht.jet d H.inverse hx).linear covTwoL
  have hd := (((ht.differential_jet H d hx).apply hn).linear covTwoL)
  have hg := hn.linear G
  have he := ((((hd.apply hx').apply hy').sub
    ((hc.apply (hg.apply hx')).apply hy')).sub
      ((hc.apply hx').apply (hg.apply hy'))).first
  simp only [add_apply,map_add,VectorTrace.covTwoL_apply] at he
  simp only [normalError,Phase.tensorN,covTwo_tensorD,Phase.T₁]
  refine he.congr_deriv ?_
  abel

end Curvature.Initial.ForcedStrip.FirstTheta.Riccati
