import Curvature.Initial.CoreAgreement.Covariant
import Curvature.Initial.ForcedStrip.FirstNormal.Half.Plans

/-!
# Round derivatives of both core geometries

The direction moves on its unit-speed great circle while the
Cartesian position remains fixed. For the normal error the second
slot includes the acceleration of the ambient sphere embedding.
For the tensor derivative take the two projections before the
angular derivative.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CoreAgreement
open Parabolic.Graph (Field Ambient Label Plane)
open Angular (Sphere planeAt)
open Annulus (Parameters CutoffInput)
open StripSelection (Frame phase)
open CutoffData (U)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open RicciCoordinates (form field)
open Inversion (Seed)
open ForcedStrip (Phase Datum Direction Types AmbientTensor)
open SelectedCartesian (core core_open)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {τ : Types} {CL ε : ℝ} {w : Sphere} {x : Ambient} {g h k : Field} {u : Seed}
    {F : Phase} {r : Bounds.Regular h u}

open ForcedStrip (JointRegular)
open ForcedStrip.FirstNormal.Half (twoSlots)

private theorem inclusion (F : Phase) : JointRegular F (fun z _ => z.val) :=
  fun _ _ _ => ⟨univ,Prod.snd,isOpen_univ,trivial,contDiffOn_snd,fun _ _ _ _ => rfl⟩

namespace Match
variable (m : Match g F r)
include m

variable (H : Datum τ CL ε g k F) (d : Direction w)
include H

theorem v : EqOn (fun x => AngularChain.d (fun z => r.a z x) w d.tangentVector)
    (F.v w g d) core := by
  intro x hx
  dsimp only
  rw [show (fun z => r.a z x) = fun z => F.a g z x from funext fun _ => m.lapse _ hx]
  exact (F.round_variations d H.inverse (H.inverse.joint_a H.ambient) (m.inside w hx)).1.symm

theorem W : EqOn (fun x => AngularChain.d (fun z => r.N z x) w d.tangentVector)
    (F.W w g d) core := by
  intro x hx
  dsimp only
  rw [show (fun z => r.N z x) = fun z => F.N g z x from funext fun _ => m.normal _ hx]
  exact (F.round_variations d H.inverse (H.inverse.joint_N H.ambient) (m.inside w hx)).1.symm

theorem Z : EqOn (fun x => AngularChain.H (fun z => r.N z x) w d.tangentVector d.tangentVector)
    (F.Z w g d) core := by
  intro x hx
  dsimp only
  rw [show (fun z => r.N z x) = fun z => F.N g z x from funext fun _ => m.normal _ hx]
  exact (F.round_variations d H.inverse (H.inverse.joint_N H.ambient) (m.inside w hx)).2.symm

theorem error (hx : x ∈ core) :
    AngularChain.d (fun z => r.N z x - z.val) w d.tangentVector = F.W w g d x - d.e ∧
    AngularChain.H (fun z => r.N z x - z.val) w d.tangentVector d.tangentVector =
      F.Z w g d x + w.val := by
  have hh := m.inside w hx
  have hn := H.inverse.joint_N H.ambient
  have he := hn.sub (inclusion F)
  have hj := ((he.jet d H.inverse hh).eq
    ((hn.jet d H.inverse hh).sub d.arc_jet) .rfl)
  have hr := F.round_variations d H.inverse he hh
  rw [show (fun z => r.N z x - z.val) = fun z => F.N g z x - z.val from
    funext fun z => congrArg (· - z.val) (m.normal z hx)]
  exact ⟨hr.1.symm.trans hj.1,hr.2.symm.trans (hj.2.trans (sub_neg_eq_add _ _))⟩

theorem T₁ : EqOn (fun x => AngularChain.d (fun z => CoreAgreement.thetaArray r z x)
    w d.tangentVector) (F.T₁ w g d) core := by
  intro x hx
  dsimp only
  rw [show (fun z => CoreAgreement.thetaArray r z x) = fun z => F.thetaArray g z x from
    funext fun _ => m.thetaArray _ hx]
  exact (F.round_variations d H.inverse (H.inverse.joint_thetaArray H.ambient)
    (m.inside w hx)).1.symm

theorem component (hx : x ∈ core) (i j : Fin 3) :
    AngularChain.d (fun z => r.theta z x (axis i) (axis j)) w d.tangentVector =
      F.T₁ w g d x (twoSlots (i,j)) := by
  let L : AmbientTensor 0 2 →L[ℝ] ℝ := EuclideanSpace.proj (twoSlots (i,j))
  have hh := m.inside w hx
  have ht := H.inverse.joint_thetaArray H.ambient
  have he := ht.post L.contDiff
  have hj := (he.jet d H.inverse hh).eq ((ht.jet d H.inverse hh).linear L) .rfl
  have hr := (F.round_variations d H.inverse he hh).1
  rw [show (fun z => r.theta z x (axis i) (axis j)) = fun z => L (F.thetaArray g z x)
    from funext fun z => m.theta z hx _ _]
  exact hr.symm.trans hj.1

theorem dPv : EqOn (r.tangential w (fun x => AngularChain.d (fun z => r.a z x) w d.tangentVector))
    (F.dP g w (F.v w g d)) core :=
  m.tangential (m.v H d) w

end Match
end Curvature.Initial.CoreAgreement
