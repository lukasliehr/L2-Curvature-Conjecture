import Curvature.Registration.Family.Scalar.Field
import Curvature.Registration.Family.Cylinder.Connection

/-!
# The scalar frame uses the given Coulomb frame

For `st:fm195-2:strip-energy`, pull the covariant derivative through
the coordinate change on the entire scalar domain. The spatial block
is exactly the signed second form. Its trace vanishes at both caps.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
open ScalarRegion (CutData Germ Field Frame)
local notation "L" => 𝓡∂ 4

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {p : Model}

theorem second_eq (hp : p ∈ I.cut.O) (i j : Spatial) :
    -I.cut.g p (Bel.Region.D I.cut.O I.cut.g I.cut.T p (I.cap.R.coordFrame p i.succ))
      (I.cap.R.coordFrame p j.succ) = I.cap.R.C.k i j (I.cap.R.Y p) := by
  let R := I.cap.R
  have he := R.derivative_pull I.cut_sub I.cut.unique hp I.cut.smoothT
    (V := R.T) (R.C.metric.smooth_normal R.slab.clock R.slab.timelike)
    (fun _ hz => R.coordT_push (I.cut_sub hz)) (R.coordFrame p i.succ)
  rw [R.coordFrame_push (I.cut_sub hp)] at he
  change -R.coordMetric p (Bel.Region.D I.cut.O R.coordMetric R.coordT p
    (R.coordFrame p i.succ)) (R.coordFrame p j.succ) = _
  erw [R.coordMetric_apply,Bel.Region.D,he,R.coordFrame_push (I.cut_sub hp)]
  rfl

def frame : Frame I.cut where
  e := I.cap.R.coordFrame
  smooth i _ hp := Germ.restrict (I.cap.R.coordFrame_smooth i _ (I.cut_sub hp)) I.cut_sub
  ortho _ hp := I.cap.R.coordFrame_ortho (I.cut_sub hp)
  first _ hp := I.cap.R.coordFrame_zero (I.cut_sub hp)
  maximal p hp := by
    have H := I.cap.R.C.trace_zero (I.cap.R.Y p)
    refine Eq.trans ?_ ((congrArg Neg.neg H).trans neg_zero)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← I.second_eq hp,neg_neg]
  lapse_le p _ := I.cap.R.cartan.lapse_le (I.cap.R.Y p)
  width_le := by
    change 0 - -(F.C * W.d) ≤ 1
    linarith [I.G.length.2]

theorem frame_push (hp : p ∈ I.cut.O) (i : Slot) :
    I.cap.R.frame p.1 p.2 (I.frame.e p i) = I.cap.R.C.e i (I.cap.R.Y p) :=
  I.cap.R.coordFrame_push (I.cut_sub hp) i

theorem D_frame (hp : p ∈ I.cut.O) (i j : Slot) :
    I.cap.R.frame p.1 p.2
      (Bel.Region.D I.cut.O I.cut.g (fun x => I.frame.e x j) p (I.frame.e p i)) =
      I.cap.R.C.metric.vectorDerivative (I.cap.R.C.e j) (I.cap.R.Y p)
        (I.cap.R.C.e i (I.cap.R.Y p)) := by
  have he := I.cap.R.derivative_pull I.cut_sub I.cut.unique hp (I.frame.smooth j)
    (V := I.cap.R.C.e j) (I.cap.R.C.smooth j) (fun _ hy => I.frame_push hy j) (I.frame.e p i)
  rw [I.frame_push hp] at he
  exact he

theorem k_eq (hp : p ∈ I.cut.O) (i j : Spatial) :
    I.frame.k p i j = I.cap.R.C.k i j (I.cap.R.Y p) := I.second_eq hp i j

variable {ι : Type*} (z : ι → I.cap.R.M → ℝ) (hz : I.Smooth z)

theorem frame_derivative (k : ι) (hp : p ∈ I.cut.Ω ∪ I.cut.Γ) (i : Slot) :
    (I.field z hz).d k p (I.frame.e p i) =
      Connection.D L (I.cap.R.C.e i) (z k) (I.cap.R.Y p) := by
  rw [I.d_eq z hz k hp,I.frame_push (I.cut.union_subset hp)]
  rfl

theorem spatial_derivative (k : ι) (hp : p ∈ I.cut.Ω ∪ I.cut.Γ) (i : Spatial) :
    (I.field z hz).d k p (I.frame.e p i.succ) = I.cap.R.C.d (z k) (I.cap.R.Y p) i :=
  I.frame_derivative z hz k hp i.succ

theorem normal_derivative (k : ι) (hp : p ∈ I.cut.Ω ∪ I.cut.Γ) :
    (I.field z hz).d k p (I.cut.T p) = I.cap.R.C.T (z k) (I.cap.R.Y p) := by
  rw [← I.frame.first _ (I.cut.union_subset hp)]
  exact I.frame_derivative z hz k hp 0

end Curvature.Registration.Family.Base
