import Curvature.LowReference.Errors.Theorem
import Curvature.LowReference.PreparedPrefix.Result
import Curvature.Preparation.Angular.Existence

/-!
# The uniform error bound at the fixed parameters

The implication of `st:fd180-5:signed-tolerances` in step 1 of Lemma `st:xt-208:preparation-exists`.
Let the prepared fields of `st:zp-s147:prefix-fields` exist on every selected prefix with
`η ≤ θ₁₄₇`, and let these fields give an error record at `K_R` for `η ≤ η_err`. Then
`θ₁₄₇,η_err,K_R` are error tolerances at the low parameters `P(1)` and exactly at the tolerances
`d_low`, `η_low`, `a_q` of `P(1)`. Every normal record over these low parameters gives, by
Lemma `st:fd180-5:prepared`, a selected input on the same product with the cap systems of `P(2)`.
The multipliers `C₀`, `M`, `d_*`, the size and the product come after the three numbers, and cap
size zero is included.
-/

open Set
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Preparation

open Aggregation (FieldChoices PrefixFields)
open Aggregation.AssembledError (ErrorRecord)
open Aggregation.PrefixData (CapBounds Choices Input)
open Initial.Annulus (Parameters)
open LowReference.CapCore (recordProduct)
open LowReference.PreparedPrefix (prepared_input)
open NormalRecord (ErrorTolerances InputTolerances Low Multipliers QualitativeGuarantee)

section General

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {b : CapBounds} {C : Choices p b} {L : Low p} {T : InputTolerances}

/-- Error tolerances from the prepared fields. The choices `C` of the selected prefix have the low
parameters `L`, and the tolerances of `T` are within those of `C`. The number `a_q` has the property
of `st:fd152-4:prefix-inputs`. -/
theorem errorTolerances_admissible (hL : C.low = L) (hd : T.dlow ≤ C.tolerance)
    (ho : T.ηlow ≤ C.optical) (he : T.ηlow ≤ C.energy)
    (hq : QualitativeGuarantee.{u} L.choices T.aq) {E : FieldChoices C} {θ ηerr KR B : ℝ}
    (hθ : θ ∈ Ioc (0:ℝ) (1/64)) (hη : ηerr ∈ Ioc (0:ℝ) (1/64)) (hK : 1 ≤ KR)
    (hF : ∀ {μ : Multipliers C.low} {ε : ℝ} (X : Input.{u} C μ ε), X.record.q.η ≤ θ →
      Nonempty (PrefixFields E X B))
    (hE : ∀ {μ : Multipliers C.low} {ε : ℝ} {X : Input.{u} C μ ε} (_ : PrefixFields E X B),
      X.record.q.η ≤ ηerr → ErrorRecord (recordProduct X.record) KR X.record.q.η) :
    (⟨θ,ηerr,KR⟩ : ErrorTolerances).Admissible.{u} L T := by
  subst hL
  refine ⟨hθ,hη,hK,fun {μ ε} N h₁ h₂ h₃ h₄ => ?_⟩
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₄
  obtain ⟨X,-,-,rfl,-⟩ := prepared_input C hq N (h₁.trans hd)
    (((le_max_left _ _).trans h₂).trans ho) (((le_max_right _ _).trans h₂).trans he) h₃
    fun _ θ => Optical.PhaseSlab.planeBasis θ
  obtain ⟨F⟩ := hF X h₅
  exact hE F h₆

end General

variable {I : InitialParameters} {P : LowParameters.{u} I}

/-- **The implication of `st:fd180-5:signed-tolerances` at `P(1),P(2)`.** The numbers `θ₁₄₇`,
`η_err`, `K_R` of the two theorems on the prepared fields are error tolerances at the low parameters
and the input tolerances of `P(1)`. -/
theorem AngularParameters.tolerances_admissible (Q : AngularParameters P)
    {E : FieldChoices Q.full.choices} {θ ηerr KR B : ℝ} (hθ : θ ∈ Ioc (0:ℝ) (1/64))
    (hη : ηerr ∈ Ioc (0:ℝ) (1/64)) (hK : 1 ≤ KR)
    (hF : ∀ {μ : Multipliers Q.full.low} {ε : ℝ} (X : Input.{u} Q.full.choices μ ε),
      X.record.q.η ≤ θ → Nonempty (PrefixFields E X B))
    (hE : ∀ {μ : Multipliers Q.full.low} {ε : ℝ} {X : Input.{u} Q.full.choices μ ε}
      (_ : PrefixFields E X B), X.record.q.η ≤ ηerr →
        ErrorRecord (recordProduct X.record) KR X.record.q.η) :
    (⟨θ,ηerr,KR⟩ : ErrorTolerances).Admissible.{u} P.common.low P.common.input :=
  errorTolerances_admissible (C := Q.full.choices) Q.same.1.2.1 Q.thresholds.1.ge
    Q.thresholds.2.1.ge Q.thresholds.2.2.ge P.prepared.input.qualitative hθ hη hK hF hE

end Curvature.Preparation
