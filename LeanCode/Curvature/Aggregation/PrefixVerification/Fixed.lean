import Curvature.Aggregation.PrefixVerification.Verification
import Curvature.Preparation.Parameters

/-!
# The hypotheses of the verification at the fixed parameters

The parameters `P(1)` and `P(2)` of `st:ff208-1:inputs` satisfy the hypotheses of
`st:zp-s147:prepared-prefix`. The optical constants are those of `P(1)` at the same preparation and
low bound `K₀`, with the same `C_br`. The threshold `d_low` of the distortion is at most `d₀` and
`d_opt`, the separate threshold `η_low` of `M²ε` is at most `η_opt`, and the exterior cutoff
`1 - χ₀` has the bound `B_q ≥ 1` of `P(1)`. So the prepared choices, the threshold and the bound of
the theorem exist at these parameters.
-/

open Set
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixVerification

open NormalRecord (Multipliers)
open Optical.Lapse.FixedExterior (ExteriorCutoff)
open PrefixData (BaseChoices Domain Input)
open Preparation (AngularParameters InitialParameters LowParameters)

variable {I : InitialParameters} {P : LowParameters.{u} I}

/-- All hypotheses of the verification on the parameters hold for `P(1)` and `P(2)`. -/
theorem fixed_inputs (Q : AngularParameters P) :
    P.optical.Guarantee.{u} Q.full.low.choices P.common.low.K₀ ∧
    P.optical.bootstrap.broad ≤ Q.full.Cbr ∧
    Q.full.tolerance ≤ min Q.full.low.exterior.d₀ P.optical.record.distortion ∧
    Q.full.energy ≤ P.optical.threshold ∧
    (1 ≤ P.Bq ∧ ExteriorCutoff (normalEnd Q.full.R₀) P.Bq Q.full.R₁
      fun x => ((1 - Q.full.χ₀ x : ℝ) : ℂ)) := by
  have key : ∀ b : BaseChoices I.annulus, b = P.base →
      P.optical.Guarantee.{u} b.low.choices P.common.low.K₀ ∧
      b.tolerance ≤ min b.low.exterior.d₀ P.optical.record.distortion ∧
      b.energy ≤ P.optical.threshold ∧
      ExteriorCutoff (normalEnd b.R₀) P.Bq b.R₁ fun x => ((1 - b.χ₀ x : ℝ) : ℂ) := by
    rintro _ rfl
    obtain ⟨-,-,h₁,h₂,-⟩ := P.dlow_le
    refine ⟨?_,?_,P.thresholds_eq.2.2.trans_le P.ηlow_le.2.1,P.outer⟩
    · rw [P.low_eq]
      exact P.guarantee
    · rw [P.low_eq]
      exact P.thresholds_eq.1.trans_le (le_min h₂ h₁)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := key _ Q.same.1.1
  exact ⟨h₁,Q.same.2.1.2.ge,h₂,h₃,P.one_le_Bq,h₄⟩

/-- **Theorem** `st:zp-s147:prepared-prefix` at `P(1)` and `P(2)`, with the exterior bound `B_q` of
`P(1)`. The choices `E`, the threshold `θ` and the bound `B` precede the multipliers and the
data. -/
theorem prepared_prefix_fixed (Q : AngularParameters P) :
    ∃ E : FieldChoices Q.full.choices, E.optical.Bq = P.Bq ∧ ∃ θ ∈ Ioc (0:ℝ) (1/64),
      ∃ B : ℝ, 1 ≤ B ∧ ∀ {μ : Multipliers Q.full.low} {ε : ℝ} (X : Input.{u} Q.full.choices μ ε),
        X.record.q.η ≤ θ → Nonempty (Domain Q.full.toDomainChoices X) ∧
          Nonempty (PrefixFields E X B) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := fixed_inputs Q
  obtain ⟨E,⟨hE,-⟩,h⟩ := prepared_prefix Q.full Q.fitted h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨E,hE,h⟩

/-- The form of the theorem which the choice of the numerical record uses. -/
theorem exists_fields_fixed (Q : AngularParameters P) :
    ∃ E : FieldChoices Q.full.choices, ∃ θ ∈ Ioc (0:ℝ) (1/64), ∃ B : ℝ, 1 ≤ B ∧
      ∀ {μ : Multipliers Q.full.low} {ε : ℝ} (X : Input.{u} Q.full.choices μ ε),
        X.record.q.η ≤ θ → Nonempty (PrefixFields E X B) := by
  obtain ⟨E,-,θ,hθ,B,hB,h⟩ := prepared_prefix_fixed Q
  exact ⟨E,θ,hθ,B,hB,fun X hX => (h X hX).2⟩

end Curvature.Aggregation.PrefixVerification
