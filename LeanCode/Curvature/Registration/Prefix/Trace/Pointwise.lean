import Curvature.Registration.Prefix.Trace.Patch
import Curvature.Registration.Prefix.Trace.Components

/-!
# Comparing the graph observer with the reference observer

For `jet:trace`, the boost is bounded by the registered constant
on the entire open graph. This bounds the frame coefficients of
every unit observer vector and compares every ambient jet with its
transported physical norm.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Model)
open SpatialCap (times)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)
namespace Family.Base

open JetTrace
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Family.Base W F A)
variable {x : X}

def jetValue (q : ℕ) (x : X) := I.cap.R.sizeAt q (I.graphPoint x)
def graphA (x : X) := I.cap.R.arrayLength I.cap.R.C.A (I.graphPoint x)

theorem graph_angle (hx : x ∈ I.cut.B) :
    let a := -I.cap.R.g (I.graphPoint x) (I.cap.R.T (I.graphPoint x)) (I.graphUnit x)
    0 < a ∧ a ≤ F.Λ := by
  intro a
  have ht := (I.graph_normal hx).2.1
  have hu := I.cut.tilt_le _ hx
  change -I.cap.R.coordMetric (I.cut.graph x) (I.cap.R.coordT (I.cut.graph x)) (I.cut.T₀ x) ≤ F.Λ at hu
  rw [I.cap.R.coordMetric_apply,I.cap.R.coordT_push (I.cut_sub (I.cut.graph_sub hx))] at hu
  exact ⟨neg_pos.mpr ((I.cap.R.C.metric.symm _ _ _).trans_lt ht),hu⟩

theorem graph_frame_bound (hx : x ∈ I.cut.B) (V : TangentSpace L (I.graphPoint x))
    (hv : Observer.form (I.cap.R.g (I.graphPoint x)).toBilinForm (I.graphUnit x) V V = 1)
    (a : Slot) : |(I.cap.R.C.frame (I.graphPoint x)).repr V a| ≤ angle F := by
  let R := I.cap.R
  let p := I.graphPoint x
  have ht := normal_unit (R.C.timelike p)
  have hc := (R.C.metric.observer_form_comparison ht (I.graph_normal hx).1
    ((R.C.metric.symm _ _ _).trans_lt (I.graph_normal hx).2.1)).2 V
  have ho : Observer.OrthoFrame (Observer.form (R.g p).toBilinForm (R.T p)) (R.C.frame p) := by
    rw [UnitSlab.T,← R.C.first p]
    exact (R.C.orthonormal _).ortho
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have hi := Finset.single_le_sum (f := fun i => (R.C.frame p).repr V i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  rw [← ho.squared] at hi
  refine hi.trans (hc.2.trans ?_)
  rw [hv,mul_one]
  have hh := I.graph_angle hx
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hh.1.le hh.2 2) (by norm_num))

theorem jetValue_le (hx : x ∈ I.cut.B) {q j : ℕ} (hj : q ≤ j) :
    I.jetValue q x ≤ rankCost F j * I.physicalLength q x := by
  let R := I.cap.R
  let p := I.graphPoint x
  let Z := R.W q p
  let T := I.graphUnit x
  have ht : R.g p T T = -1 := (I.graph_normal hx).1
  have he : R.C.metric.observerNorm ht Z = I.physicalLength q x := by
    have hh := I.G.graph_sq q hx
    rw [FamilyGeometry.graphSq,FamilyGeometry.graph,UnitSlab.jetSq,
      dif_pos (I.G.unit x (ball_subset_ball F.outer.le hx))] at hh
    change ‖R.C.metric.observerNorm ht Z‖ₑ ^ 2 = ‖I.physicalLength q x‖ₑ ^ 2 at hh
    have h₀ := R.C.metric.observerNorm_nonneg ht Z
    rw [Real.enorm_of_nonneg h₀,Real.enorm_of_nonneg (I.physical_nonneg q x)] at hh
    exact (ENNReal.ofReal_eq_ofReal_iff h₀ (I.physical_nonneg q x)).mp
      ((ENNReal.pow_right_strictMono (by decide : (2:ℕ) ≠ 0)).injective hh)
  have h := I.graph_angle hx
  have hT := normal_unit (R.C.timelike p)
  have hc := (R.C.metric.observerSquared_comparison hT ht (neg_pos.mp h.1) Z).2
  have hp := I.physical_nonneg q x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (angle_ge F) (Nat.add_le_add_left hj 4)) hp)
  rw [jetValue,UnitSlab.sizeAt,R.w_length,← he]
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg (angle_pos F).le _)
    (R.C.metric.observerNorm_nonneg _ _))
  rw [mul_pow,pow_right_comm,angle,Real.sq_sqrt (by positivity)]
  change R.C.metric.observerNorm hT Z ^ 2 ≤ _ * (R.C.metric.observerNorm ht Z)^2
  rw [R.C.metric.observerNorm_sq,R.C.metric.observerNorm_sq]
  rw [zero_add] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h.1.le h.2 2) (by norm_num))) _)
    (R.C.metric.observerSquared_nonneg _ _))

def slopeBound (j q : ℕ) (x : X) := speed F *
  (rankCost F j * I.physicalLength (q+1) x + slots j * (I.graphA x * I.jetValue q x))

theorem slopeBound_nonneg (j q : ℕ) (x : X) : 0 ≤ I.slopeBound j q x :=
  mul_nonneg (speed_pos F).le (add_nonneg
    (mul_nonneg (rankCost_pos _ _).le (I.physical_nonneg _ _))
    (mul_nonneg (slots_pos _).le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

end Family.Base
end Curvature.Registration
