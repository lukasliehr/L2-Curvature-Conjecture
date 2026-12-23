import Curvature.Preparation.Parameters

/-!
# The numerical record of a common preparation

The end of step 1 and the beginning of step 2 of Lemma `st:xt-208:preparation-exists`. Error
tolerances at the low parameters `P(1)` give the fixed preparation of `st:fd180-6:numbers`, with the
two ceilings at this `θ₁₄₇`. The Hessian family and the tolerances of `P(1)` satisfy the tests of
`scale:unit`, so Lemma `st:fd180-6:choose` extends them to one numerical record with
`0 < η_u ≤ η_err/2 ≤ 1`. The numbers `c_u = 1/(C_prep C₀ M_u)` and `c_h = c_u/√20` of the record
satisfy `0 < c_u ≤ 1` and `0 < c_h ≤ 1/2`.
-/

open Set
noncomputable section

universe u

namespace Curvature.Preparation

open LowReference.Selected (SignedNumbers)
open NormalRecord (ErrorTolerances NumericalRecord)

/-- `0 < c_u = 1/(C_prep C₀ M) ≤ 1` and `0 < c_u/√20 ≤ 1/2`. -/
theorem terminal_factor (q : SignedNumbers) :
    (0 < q.cu ∧ q.cu ≤ 1) ∧ q.cu / √20 ∈ Ioc (0:ℝ) (1/2) := by
  have h₀ : 0 < q.cu := q.positive.2.2.2
  have h₁ : (1:ℝ) ≤ q.Cprep * q.C₀ * q.M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_two.trans q.Cprep_le.1) (by linarith [q.C₀_le.1])) q.one_le
  have h₂ : q.cu ≤ 1 := div_le_one_of_le₀ h₁ (zero_le_one.trans h₁)
  have h₃ : (2:ℝ) ≤ √20 := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨⟨h₀,h₂⟩,div_pos h₀ (two_pos.trans_le h₃),?_⟩
  exact div_le_div₀ zero_le_one h₂ two_pos h₃

variable {I : InitialParameters}

/-- **The numerical record over `P(1)`.** For all error tolerances at the low parameters and the
input tolerances of `P(1)` there is a numerical record over the fixed preparation `P.unit hT`. It
has the Hessian family and the tolerances of `P(1)`, and `0 < η_u ≤ η_err/2 ≤ 1`. -/
theorem LowParameters.exists_numbers (P : LowParameters.{u} I) {T : ErrorTolerances}
    (hT : T.Admissible.{u} P.common.low P.common.input) : ∃ R : NumericalRecord (P.unit hT),
      (R.budget.family = P.family ∧ R.budget.γ = P.γ ∧ R.budget.β = P.β) ∧
        0 < R.η₀ ∧ R.η₀ ≤ T.ηerr / 2 ∧ T.ηerr / 2 ≤ 1 := by
  obtain ⟨R,h₁,h₂,h₃,-⟩ := NormalRecord.exists_numerical_record (P.unit hT) P.tolerances
  exact ⟨R,⟨h₁,h₂,h₃⟩,R.size.2.2.1,R.size.2.1,by linarith [hT.ηerr_mem.2]⟩

end Curvature.Preparation
