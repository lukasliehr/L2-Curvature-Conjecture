import Curvature.Aggregation.AssembledError.PhysicalError
import Curvature.Aggregation.PreparedPrefix.Choices
import Curvature.Aggregation.SignedEstimate.Theorem

/-!
# Errors on a prepared signed prefix with a physical datum

For `st:zp-s180:errors`, before the fields are placed on a selected prefix. The prepared choices `P`
fix the domain thresholds and the physical parameters. The threshold `η_err` is the one of
`st:a20-physical-error:estimate` and precedes `C_TP`. The signed estimate `st:p1-signed:theorem`
gives one `C_TP` for all prepared prefixes, with either datum sign and either branch, and the
physical estimate at this constant gives `K_R`. A physical datum at any `M,C₀ ≥ 1` with
`η = C₀Mϵ ≤ η_err`, whose prefix is prepared, satisfies the signed test at `C_TP` and has an error
record at `(K_R,η)` for its ordered pair.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open AssembledError (ErrorRecord PhaseProduct)
open Initial.Annulus (Parameters)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The signed estimate and the physical estimate with common constants. The three numbers depend on
the prepared choices only. -/
theorem prepared_errors (P : PreparedChoices p) :
    ∃ ηerr ∈ Ioc (0:ℝ) (1/64), ∃ CTP : ℝ, 0 ≤ CTP ∧ ∃ KR : ℝ, 1 ≤ KR ∧
      (∀ {S η : ℝ} (X : SignedPrefix P.toPrefixChoices S η), IsPrepared P X →
        X.SignedBound CTP) ∧
      ∀ {S η : ℝ} (D : PhysicalData P.physical S η), IsPrepared P D.toSignedPrefix → η ≤ ηerr →
        D.SignedTest CTP ∧ ErrorRecord (.ofPrefix D.toSignedPrefix) KR η ∧
          (PhaseProduct.ofPrefix D.toSignedPrefix).UniqueOperators := by
  obtain ⟨ηerr,hη,H⟩ := physical_error P.physical
  obtain ⟨CTP,hT,h₁,-⟩ := signed_estimate P
  obtain ⟨Cerr,-,h₂⟩ := H CTP hT
  refine ⟨ηerr,hη,CTP,hT,max 1 Cerr,le_max_left _ _,h₁,fun D hD hs => ?_⟩
  have h₃ : D.SignedTest CTP := (h₁ D.toSignedPrefix hD).physical hT
  exact ⟨h₃,(h₂ D hs h₃).2⟩

end Curvature.Aggregation
