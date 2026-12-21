import Curvature.Heat.Scale.Power
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The square root of the resolvent as an isometry onto the form domain

Use the dense maps from H given by the square root, with target H,
and the variational solution, with target V. The identity on their
common source preserves the induced norms and extends uniquely.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Heat.ClosedForm

open Interpolation
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (F : ClosedForm H V)

/-- The operator acting on H. The codomain norm changes in `formEquiv`. -/
def halfPower : H →L[ℂ] H := Scale.power F.resolvent_positiveContraction (1/2)

theorem halfPower_square (x : H) :
    F.halfPower (F.halfPower x) = F.resolvent x :=
  DFunLike.congr_fun (Scale.power_half F.resolvent_positiveContraction) x

theorem halfPower_symmetric (x y : H) :
    ⟪F.halfPower x,y⟫_ℂ = ⟪x,F.halfPower y⟫_ℂ :=
  (Scale.power_symm F.resolvent_positiveContraction (1/2)).isSymmetric x y

theorem halfPower_dense : DenseRange F.halfPower :=
  Scale.dense F.resolvent_positiveContraction F.resolvent_injective (by norm_num)

theorem norm_resolventV (x : H) : ‖F.resolventV x‖ = ‖F.halfPower x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [F.norm_sq_resolventV,← F.halfPower_square,F.halfPower_symmetric]
  simp

/-- R^(1/2), now viewed as a surjective linear isometry onto V. -/
def formEquiv : H ≃ₗᵢ[ℂ] V :=
  (LinearEquiv.refl ℂ H).extendOfIsometry F.halfPower.toLinearMap F.resolventV.toLinearMap
    F.halfPower_dense F.resolventV_dense F.norm_resolventV

theorem formEquiv_halfPower (x : H) :
    F.formEquiv (F.halfPower x) = F.resolventV x :=
  LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ H) F.halfPower.toLinearMap
    F.resolventV.toLinearMap F.halfPower_dense F.resolventV_dense F.norm_resolventV x

theorem iota_formEquiv (x : H) : F.iota (F.formEquiv x) = F.halfPower x := by
  have he : F.iota ∘ F.formEquiv = F.halfPower := by
    refine F.halfPower_dense.equalizer (by fun_prop) F.halfPower.continuous ?_
    funext y
    simp only [Function.comp_apply,F.formEquiv_halfPower,F.halfPower_square,F.resolvent_apply]
  exact congrFun he x

theorem halfPower_symm (v : V) : F.halfPower (F.formEquiv.symm v) = F.iota v := by
  rw [← F.iota_formEquiv,LinearIsometryEquiv.apply_symm_apply]

theorem halfPower_range : F.halfPower.range = F.iota.range := by
  apply SetLike.ext
  intro x
  exact ⟨fun ⟨h,hh⟩ => ⟨F.formEquiv h,(F.iota_formEquiv h).trans hh⟩,
    fun ⟨v,hv⟩ => ⟨F.formEquiv.symm v,(F.halfPower_symm v).trans hv⟩⟩

theorem quarter_eq_power :
    F.quarter = Scale.power F.resolvent_positiveContraction (1/2/2) := by
  rw [show (1:ℝ)/2/2 = 1/4 by norm_num,Scale.power,Scale.symbol_quarter]
  rfl

theorem quarter_mul_quarter : F.quarter * F.quarter = F.halfPower := by
  rw [F.quarter_eq_power,Scale.power_mul _ (by norm_num) (by norm_num),halfPower]
  norm_num

end Curvature.Heat.ClosedForm
