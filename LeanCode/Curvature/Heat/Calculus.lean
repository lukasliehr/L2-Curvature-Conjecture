import Curvature.Heat.Calculus.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bochner integration of the continuous calculus

Part 5, `st:heat-a:calculus` (4). The hypothesis is integrability in the
supremum norm. The resulting operator integral uses the operator norm.
Both evaluation at an interval point and the first-linear matrix
coefficients commute with this integral.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Curvature.Heat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Matrix coefficient, viewed as a bounded map on the real operator space. -/
def operatorPair (y z : H) : (H →L[ℂ] H) →L[ℝ] ℂ :=
  ((innerSL ℂ z).comp (ContinuousLinearMap.apply ℂ H y)).restrictScalars ℝ

@[simp] theorem operatorPair_apply (y z : H) (T : H →L[ℂ] H) :
    operatorPair y z T = ⟪z, T y⟫_ℂ := rfl

theorem norm_operatorPair_le (y z : H) : ‖operatorPair y z‖ ≤ ‖y‖ * ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro T
  calc
    ‖operatorPair y z T‖ ≤ ‖z‖ * ‖T y‖ := norm_inner_le_norm z (T y)
    _ ≤ ‖z‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg _)
    _ = ‖y‖ * ‖z‖ * ‖T‖ := by ac_rfl

theorem norm_eval_le (r : Y) : ‖(ContinuousMap.evalCLM ℝ r : C(Y, ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  exact f.norm_coe_le_norm r

namespace IsPositiveContraction

variable [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsPositiveContraction R)

/-- Integrability and the three corresponding integral identities. -/
theorem integral_calculus {u : X → C(Y, ℝ)} (hu : Integrable u μ) :
    Integrable (fun x => hR.calculus (u x)) μ ∧
    (∫ x, hR.calculus (u x) ∂μ) = hR.calculus (∫ x, u x ∂μ) ∧
    (∀ r : Y, Integrable (fun x => u x r) μ ∧
      (∫ x, u x ∂μ) r = ∫ x, u x r ∂μ) ∧
    ∀ y z : H, Integrable (fun x => ⟪z, hR.calculus (u x) y⟫_ℂ) μ ∧
      (∫ x, ⟪z, hR.calculus (u x) y⟫_ℂ ∂μ) = ⟪z, hR.calculus (∫ x, u x ∂μ) y⟫_ℂ := by
  refine ⟨hR.calculusCLM.integrable_comp hu, hR.calculusCLM.integral_comp_comm hu, ?_, ?_⟩
  · intro r
    exact ⟨(ContinuousMap.evalCLM ℝ r).integrable_comp hu, ContinuousMap.integral_apply hu r⟩
  · intro y z
    let L := (operatorPair y z).comp hR.calculusCLM
    exact ⟨L.integrable_comp hu, L.integral_comp_comm hu⟩

end IsPositiveContraction
end Curvature.Heat
