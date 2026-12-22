import Curvature.Optical.Bootstrap.Resolvent.Summands.Covector

/-!
# Real entries of the trace-free summand

Extend the inclusion to the full ambient list by the orthogonal
projection of `st:ff110-1:data`. This preserves the operator norm
one and commutes with the rotation in both covector slots.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent.Columns

open Sharp.Frame (ListSpace)
open Hodge.Components (action action_apply)
open Massive (stf stfProject stfProject_fixed stfProject_mem turn turnTensor)
open Massive.Commutator (tensorS)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 350000

theorem norm_stf (u : ListSpace 2) : ‖stfProject ℝ u‖ ≤ ‖u‖ := by
  by_cases hz : stfProject ℝ u = 0
  · rw [hz,norm_zero]
    exact norm_nonneg _
  have h := Massive.stfProject_orthogonal ℝ u (stfProject_mem ℝ u)
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [← sq,← sub_eq_zero.mp h]
  exact real_inner_le_norm _ _

theorem include_stf {u : ListSpace 2} (hu : u ∈ stf ℝ) : includeReal u ∈ stf ℂ := by
  refine ⟨fun i j => congrArg Complex.ofReal (hu.1 i j),?_⟩
  simp only [includeReal_apply,← Complex.ofReal_sum,hu.2,Complex.ofReal_zero]

def includeTwo : ListSpace 2 →L[ℝ] stf ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun u := ⟨includeReal (stfProject ℝ u),include_stf (stfProject_mem ℝ u)⟩
    map_add' u v := Subtype.ext (map_add (includeReal.comp (stfProject ℝ)) u v)
    map_smul' c u := Subtype.ext (map_smul (includeReal.comp (stfProject ℝ)) c u) }

theorem includeTwo_val (u : ListSpace 2) : (includeTwo u).val = includeReal (stfProject ℝ u) := rfl

theorem includeTwo_le (u : ListSpace 2) : ‖includeTwo u‖ ≤ ‖u‖ :=
  (norm_includeReal (stfProject ℝ u)).trans_le (norm_stf u)

def takeTwo : stf ℂ →L[ℝ] ListSpace 2 :=
  takeReal.comp ((stf ℂ).subtypeL.restrictScalars ℝ)

theorem takeTwo_le (u : stf ℂ) : ‖takeTwo u‖ ≤ ‖u‖ := takeReal_le u.val

theorem takeTwo_apply (u : stf ℂ) : takeTwo u = takeReal u.val := rfl

theorem takeTwo_mem (u : stf ℂ) : takeTwo u ∈ stf ℝ := by
  refine ⟨fun i j => congrArg Complex.re (u.property.1 i j),?_⟩
  simp only [takeTwo_apply,takeReal_apply,← Complex.re_sum,u.property.2,Complex.zero_re]

theorem take_include_two {u : ListSpace 2} (hu : u ∈ stf ℝ) : takeTwo (includeTwo u) = u := by
  rw [takeTwo_apply,includeTwo_val,stfProject_fixed ℝ hu]
  rfl

theorem include_action (u : ListSpace 2) :
    includeReal (action turn u) = action turn (includeReal u) := by
  apply PiLp.ext
  intro w
  simp only [includeReal_apply,action_apply,Complex.ofReal_sum,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_mul]

theorem take_action (u : Hodge.Components ℂ 2) :
    takeReal (action turn u) = action turn (takeReal u) := by
  apply PiLp.ext
  intro w
  simp [takeReal_apply,action_apply,Complex.real_smul]

theorem include_turn_two (u : ListSpace 2) :
    turnTensor (includeTwo u) = includeTwo (tensorS ℝ 2 u) := by
  apply Subtype.ext
  rw [Massive.turnTensor_apply,includeTwo_val,includeTwo_val,← include_action,
    Massive.stfProject_action ℝ _ Massive.turn_skew]
  change _ = includeReal (stfProject ℝ (-action turn u))
  rw [map_neg,map_neg]

theorem take_turn_two (u : stf ℂ) : takeTwo (turnTensor u) = tensorS ℝ 2 (takeTwo u) := by
  rw [takeTwo_apply,Massive.turnTensor_apply,map_neg,take_action]
  rfl

end Curvature.Optical.Bootstrap.Resolvent.Columns
