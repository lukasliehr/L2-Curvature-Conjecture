import Curvature.Initial.ForcedStrip.Forcing.Joint.Flux
import Curvature.Initial.ForcedStrip.Forcing.Joint.Source

/-!
# Scalar identities on both closed faces

Lemma 49.16 (`st:initial-angular:r-forcing`). The identities in the
angular direction use only the closed-strip spatial differential.
Continuity of this differential and the fixed graph frames suffices
for the passage to the end levels.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} (H : Datum τ CL ε g k F) (d : Direction w)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "K" => F.kNN g k w
local notation "Dₙ" => F.nScalar g w
local notation "S" => F.S w
local notation "L" => (fun y => (F.a g w y)⁻¹)
local notation "Dₓ" => fderivWithin ℝ

local notation "Y" => bracket F g w d
local notation "Q" => F.nScalar g w (F.q g w)
local notation "α" => F.alpha g w

include H

theorem mul_divP {f : Ambient → ℝ} {V : Ambient → Ambient} (hx : x ∈ S)
    (hf : DifferentiableWithinAt ℝ f S x) (hV : DifferentiableWithinAt ℝ V S x)
    (ht : F.du w x (V x) = 0) :
    f x * F.divP g w V x =
      F.divP g w (fun z => f z • V z) x - form (g x) (F.dP g w f x) (V x) := by
  have hp := H.ambient.data.positive
  rw [divP_mul H hx hf hV ht,Phase.dP,F.projection_adjoint hp,
    F.projection_fixed w hp H.inverse hx _ ht,F.scalar_musical hp,add_sub_cancel_right]

namespace Joint
variable {f : Ambient → ℝ} {V U : Ambient → Ambient}

theorem smooth_n (hf : ContDiffOn ℝ ∞ f S) : ContDiffOn ℝ ∞ (Dₙ f) S := by
  rw [show Dₙ f = fun y => Dₓ f S y (N y) from funext fun y => F.nScalar_eq
    H.ambient.data.positive w y f]
  exact (hf.fderivWithin (F.unique w) (m := ∞) (by simp)).clm_apply
    ((H.inverse.joint_N H.ambient).restrict w).smooth

theorem smooth_D (hv : ContDiffOn ℝ ∞ V S) (hu : ContDiffOn ℝ ∞ U S) :
    ContDiffOn ℝ ∞ (fun y => F.vectorD g w V y (U y)) S :=
  ((hv.fderivWithin (F.unique w) (m := ∞) (by simp)).clm_apply hu).add
    ((((H.ambient.joint_connection F).restrict w).smooth.clm_apply hu).clm_apply hv)

theorem smooth_divP (hv : ContDiffOn ℝ ∞ V S) : ContDiffOn ℝ ∞ (F.divP g w V) S :=
  ContDiffOn.sum fun i _ =>
    let he := VectorTrace.smooth_leafFrame H w i
    (((H.ambient.joint_form F).restrict w).smooth.clm_apply (smooth_D H hv he)).clm_apply he

theorem smooth_bracket : ContDiffOn ℝ ∞ Y S := by
  have hw := (H.inverse.regular_W H.ambient d).smooth
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth
  have hh : ContDiffOn ℝ ∞ (fun y => F.shape g w y (W y)) S := by
    refine (smooth_D H hn hw).congr ?_
    intro y hy
    exact (VectorTrace.tangent_normal_derivative H hy (W y)
      (FirstNormal.W_tangent H d hy)).2.symm
  exact (smooth_D H hw hn).sub hh

theorem smooth_inv (w : Sphere) :
    ContDiffOn ℝ ∞ (fun y => (F.a g w y)⁻¹) (F.S w) :=
  ((H.inverse.joint_a H.ambient).restrict w).smooth.inv
    fun _ hy => (H.inverse.a_pos H.ambient.data.positive w hy).ne'

theorem smooth_W_action (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun y => Dₓ f S y (W y)) S :=
  (hf.fderivWithin (F.unique w) (m := ∞) (by simp)).clm_apply
    (H.inverse.regular_W H.ambient d).smooth

end Joint

open Joint

theorem N_WK_closed (hx : x ∈ S) :
    Dₙ (fun y => Dₓ K S y (W y)) x =
      F.divP g w (fun y => Dₙ K y • W y) x -
        F.divP g w W x * Dₙ K x + Dₓ K S x (Y x) := by
  have hk : ContDiffOn ℝ ∞ K S := (H.joint_kNN.restrict w).smooth
  have hn := smooth_n H hk
  have hw := (H.inverse.regular_W H.ambient d).smooth
  have hb := (hk.fderivWithin (F.unique w) (m := ∞) (by simp)).clm_apply (smooth_bracket H d)
  exact FirstNormal.closed_eq (smooth_n H (smooth_W_action H d hk)).continuousOn
    (((smooth_divP H (hn.smul hw)).sub ((smooth_divP H hw).mul hn)).add hb).continuousOn
    (fun _ hy => N_WK H d hy) hx

theorem L_N_Wq_closed (hx : x ∈ S) :
    (a x)⁻¹ * Dₙ (fun y => Dₓ q S y (W y)) x =
      F.divP g w (fun y => Q y • (L y • W y)) x -
        (F.divP g w (fun y => L y • W y) x +
          (a x)⁻¹ * form (g x) (α x) (W x)) * Q x +
        (a x)⁻¹ * form (g x) (Y x) (F.dP g w q x) := by
  have hq := (H.inverse.joint_q H.ambient).restrict w
  have hn := smooth_n H hq.smooth
  have hw := (H.inverse.regular_W H.ambient d).smooth
  have hl := smooth_inv H w
  have hg := ((H.ambient.joint_form F).restrict w).smooth
  have ha := (hg.clm_apply ((H.inverse.joint_alpha H.ambient).restrict w).smooth).clm_apply hw
  have hb := (hg.clm_apply (smooth_bracket H d)).clm_apply (VectorTrace.regular_dP H hq).smooth
  have ht := hl.smul hw
  exact FirstNormal.closed_eq (hl.mul (smooth_n H (smooth_W_action H d hq.smooth))).continuousOn
    (((smooth_divP H (hn.smul ht)).sub (((smooth_divP H ht).add (hl.mul ha)).mul hn)).add
      (hl.mul hb)).continuousOn (fun _ hy => L_N_Wq H d hy) hx

theorem divP_LW_closed (hx : x ∈ S) :
    F.divP g w (fun y => L y • W y) x + (a x)⁻¹ * form (g x) (α x) (W x) =
      (a x)⁻¹ * F.H₁ w g d x - 3 * (a x)⁻¹^2 * h F g w d x := by
  have hw := (H.inverse.regular_W H.ambient d).smooth
  have hl := smooth_inv H w
  have hg := ((H.ambient.joint_form F).restrict w).smooth
  have ha := (hg.clm_apply ((H.inverse.joint_alpha H.ambient).restrict w).smooth).clm_apply hw
  have hh : ContDiffOn ℝ ∞ (h F g w d) S :=
    (hg.clm_apply hw).clm_apply ((H.inverse.joint_dP_a H.ambient).restrict w).smooth
  have ht : ContDiffOn ℝ ∞ (F.H₁ w g d) S :=
    ((H.inverse.joint_H H.ambient).variation H.inverse d 1).smooth
  exact FirstNormal.closed_eq ((smooth_divP H (hl.smul hw)).add (hl.mul ha)).continuousOn
    ((hl.mul ht).sub (((contDiffOn_const (c := (3:ℝ))).mul (hl.pow 2)).mul hh)).continuousOn
    (fun _ hy => divP_LW H d hy) hx

end Curvature.Initial.ForcedStrip.Forcing
