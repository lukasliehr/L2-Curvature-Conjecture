import Curvature.Optical.Bootstrap.Face
import Curvature.Optical.Massive.FaceTraces.Ordinary

/-!
# The two orders of the first block on a small face

Step 1 of `st:fd113-1:graph-pair`. Work on the same complex component
space at every time. The order-zero target uses the Lebesgue pivot.
The choice of models uses the common graph threshold without shrinking it.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁ clifford₁ Strong)
open Massive.Graph (Models Shifted Uniform read)
open Massive.ContinuousInverse (Coefficients)
open Massive.Slice (half)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s c L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

def models (H : Uniform (massiveCost K₀) c L block₁) (hs : h + η ≤ c) :
    ∀ t, Models block₁ (A.family.slice t) L := fun t => (H (A.family.slice t) hs).some

def shift (t : Time s) : Hs 1 2 W₁ ≃L[ℂ] L2Class 2 W₁ :=
  (Massive.FaceTraces.B (M t)).symm

def minus (t : Time s) : Hs 1 2 W₁ ≃L[ℂ] L2Class 2 W₁ :=
  (M t).minus.e.trans (Hs.zeroEquiv 2 W₁).toContinuousLinearEquiv

def halfShift (t : Time s) : Hs (1/2) 2 W₁ ≃L[ℂ] Hs (-(1/2)) 2 W₁ :=
  (M t).halfPlus.e

theorem shift_apply (t : Time s) (u : Hs 1 2 W₁) :
    shift A M t u = (Hs.zeroEquiv 2 W₁) ((M t).plus.e u) := rfl

theorem minus_apply (t : Time s) (u : Hs 1 2 W₁) :
    minus A M t u = (Hs.zeroEquiv 2 W₁) ((M t).minus.e u) := rfl

private theorem fixed_strong {d : ℂ} (S : ∀ t, Shifted block₁ (A.family.slice t) 0 1 d) :
    Strong (fun t => ((S t).e.trans
      (Hs.zeroEquiv 2 W₁).toContinuousLinearEquiv).toContinuousLinearMap) (3/2) := by
  have H := Massive.ContinuousInverse.shift (Coefficients.family A.family) le_rfl zero_le_one S
  refine ⟨H.nonneg,fun t => ContinuousLinearMap.opNorm_le_bound _ H.nonneg fun u => ?_,
    fun u => (Hs.zeroEquiv 2 W₁).continuous.comp (H.continuous u)⟩
  exact ((Hs.zeroEquiv 2 W₁).norm_map _).trans_le (H.bound t u)

theorem shift_strong :
    Strong (fun t => (shift A M t).toContinuousLinearMap) (3/2) :=
  fixed_strong A (fun t => (M t).plus)

theorem minus_strong :
    Strong (fun t => (minus A M t).toContinuousLinearMap) (3/2) :=
  fixed_strong A (fun t => (M t).minus)

theorem inverse_strong :
    Strong (fun t => (shift A M t).symm.toContinuousLinearMap) 2 :=
  Massive.FaceTraces.B_strong A.family M

theorem minusInverse_strong :
    Strong (fun t => (minus A M t).symm.toContinuousLinearMap) 2 := by
  refine Strong.inverse (U := minus A M) (minus_strong A M) (by norm_num)
    (fun t => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_)
  exact ((M t).minus.e.symm.toContinuousLinearMap.le_of_opNorm_le (M t).minus.inverse
    ((Hs.zeroEquiv 2 W₁).symm v)).trans_eq (congrArg (2 * ·) (LinearIsometryEquiv.norm_map _ _))

theorem halfShift_strong :
    Strong (fun t => (halfShift A M t).toContinuousLinearMap) (3/2) :=
  Massive.ContinuousInverse.shift (Coefficients.family A.family) (by norm_num) half.1.le
    (fun t => (M t).halfPlus)

theorem halfInverse_strong :
    Strong (fun t => (halfShift A M t).symm.toContinuousLinearMap) 2 :=
  Massive.ContinuousInverse.inverse (Coefficients.family A.family) (by norm_num) half.1.le
    (fun t => (M t).halfPlus)

local notation "lo" => (show (-(1/2):ℝ) ≤ 0 by norm_num)

theorem shift_agreement (t : Time s) (u : Hs 1 2 W₁) :
    halfShift A M t (Hs.lower half.2.le u) =
      Hs.lower lo ((Hs.zeroEquiv 2 W₁).symm (shift A M t u)) := by
  rw [shift_apply,LinearIsometryEquiv.symm_apply_apply]
  exact (M t).shift_agreement u

theorem inverse_agreement (t : Time s) (v : L2Class 2 W₁) :
    (halfShift A M t).symm (Hs.lower lo ((Hs.zeroEquiv 2 W₁).symm v)) =
      Hs.lower half.2.le ((shift A M t).symm v) :=
  (M t).inverse_agreement _

/-- At the pivot the area inverse gives the same solution in fixed components. -/
theorem inverse_area (t : Time s) (z : Massive.Area (A.family.slice t).toPlane W₁) :
    Hs.physical zero_le_one ((shift A M t).symm (read (A.family.slice t) z)) =
      read (A.family.slice t) (block₁.B (A.family.slice t).toPlane
        (clifford₁.closable _) ((M t).selfAdjoint clifford₁).2.2.1 z) := by
  rw [(M t).inverse_plus clifford₁,(M t).pivot_eq,Massive.Graph.write_read]
  rfl

end Curvature.Optical.Bootstrap.GraphPair
