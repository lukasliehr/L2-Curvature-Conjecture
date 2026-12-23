import Curvature.Aggregation.PreparedPrefix.Fields
import Curvature.LowReference.CoreData.Core
import Curvature.LowReference.Errors.Prepared

/-!
# Errors after preparation on the normalized prefix

Theorem `st:zp-s180:errors`. At fixed choices of the selected prefix and of its two fields there are
`0 < η_err ≤ 1/64`, `C_TP ≥ 0` and `K_R ≥ 1`, chosen before the multipliers, the size, the sign of
the datum and the product. For all prepared fields with `η = C₀Mε ≤ η_err` the physical input on the
branch `u₋` satisfies the signed test at `C_TP`, and the product with its original ordered phases
has an error record at `(K_R,η)` with unique annular operators on every birth cut.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation

open Angular (Space)
open AssembledError (ErrorRecord PhaseProduct)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open LowReference.CapCore (recordProduct)
open NormalRecord (Multipliers)
open Optical.NormalData (Sign minus)
open PrefixData (Choices Input)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {b : PrefixData.CapBounds} {C : Choices p b}

/-- Equal data have the same product and phases for the error record. -/
theorem AssembledError.PhaseProduct.ofDatum_congr {S : ℝ} {T T' : TransportedDatum S} (h : T = T')
    (hn : ∀ t ∈ Icc 0 S, ∀ x, T.slab.n (t,x) ∈ Icc (1/2 : ℝ) 1)
    (hn' : ∀ t ∈ Icc 0 S, ∀ x, T'.slab.n (t,x) ∈ Icc (1/2 : ℝ) 1) :
    PhaseProduct.ofDatum T hn = PhaseProduct.ofDatum T' hn' := by
  subst h
  rfl

namespace PrefixFields

variable {E : FieldChoices C} {μ : Multipliers C.low} {ε : ℝ} {X : Input.{u} C μ ε} {B : ℝ}
    (F : PrefixFields E X B)

/-- The physical input has the product and the original ordered phases of the normal record. -/
theorem product_eq : PhaseProduct.ofPrefix F.physical.toSignedPrefix = recordProduct X.record := by
  obtain ⟨Λ,h,L,-,hZ⟩ := F.selects minus
  have h₁ : F.physical.datum = X.T := (congrArg (·.datum) F.prefix_eq).trans hZ.datum
  exact PhaseProduct.ofDatum_congr h₁ F.physical.lapse (recordProduct X.record).lapse

/-- The prefix of the physical input is prepared at the choices of the signed domain. -/
theorem physical_prepared : IsPrepared E.prepared F.physical.toSignedPrefix := by
  rw [F.prefix_eq]
  exact ⟨F.domain minus⟩

end PrefixFields

/-- **Theorem** `st:zp-s180:errors`. -/
theorem prefix_errors (E : FieldChoices C) :
    ∃ ηerr ∈ Ioc (0:ℝ) (1/64), ∃ CTP : ℝ, 0 ≤ CTP ∧ ∃ KR : ℝ, 1 ≤ KR ∧
      ∀ {μ : Multipliers C.low} {ε : ℝ} {X : Input.{u} C μ ε} {B : ℝ} (F : PrefixFields E X B),
        X.record.q.η ≤ ηerr →
          F.physical.SignedTest CTP ∧ (∀ σ, (F.signed σ).SignedBound CTP) ∧
            ErrorRecord (recordProduct X.record) KR X.record.q.η ∧
              (recordProduct X.record).UniqueOperators := by
  obtain ⟨ηerr,hη,CTP,hT,KR,hK,h₁,h₂⟩ := prepared_errors E.prepared
  refine ⟨ηerr,hη,CTP,hT,KR,hK,fun {μ ε X B} F hs => ?_⟩
  obtain ⟨h₃,h₄,h₅⟩ := h₂ F.physical F.physical_prepared hs
  exact ⟨h₃,fun σ => h₁ (F.signed σ) ⟨F.domain σ⟩,
    (congrArg (fun P => ErrorRecord P KR X.record.q.η) F.product_eq).mp h₄,
    (congrArg (fun P => P.UniqueOperators) F.product_eq).mp h₅⟩

end Curvature.Aggregation
