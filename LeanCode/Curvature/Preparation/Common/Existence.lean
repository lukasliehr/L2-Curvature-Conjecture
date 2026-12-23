import Curvature.Aggregation.PrefixVerification.Fixed
import Curvature.Final.Registration
import Curvature.Preparation.Common.Numbers
import Curvature.Preparation.Common.Tolerances
import Curvature.Preparation.Initial.Existence
import Curvature.Preparation.Low.Existence

/-!
# Existence of a common preparation

The choices for Lemma `st:xt-208:preparation-exists`. They are made in the order of the text: the initial tuple `I`, the low parameters `P(1)` at `Λ_g = 2e²`, the cap parameters
`P(2)`, the number `θ₁₄₇` with the bound of the prepared fields, the numbers `η_err`, `C_TP`, `K_R`
of the error theorem, the fixed preparation with its ceilings, the numerical record, the multiplier
`M` with the threshold `η_h`, and the registration witnesses with the common size. No bound of the
initial data, label manifold, datum or development occurs.

The hypothesis is the conclusion of `st:a21-terminal-packet:actual`. It is discharged in
`Preparation/Common/Result.lean`.
-/

open Set
noncomputable section
set_option synthInstance.maxSize 3072

universe u v w z

namespace Curvature.Preparation

open Aggregation (prefix_errors)
open Aggregation.PrefixVerification (exists_fields_fixed)
open Initial.Annulus (Parameters)
open NormalRecord (NumericalRecord UnitPreparation)
open Registration (NormalizedInput)

/-- The common preparation of `st:xt-208:preparation-exists` from the terminal theorem for every
numerical record. -/
theorem exists_preparation_from
    (hterm : ∀ (E : Main.ExtensionData) {p : Parameters E.setup} {P : UnitPreparation.{0} p}
      (R : NumericalRecord P), ∃ M ηh : ℝ, 1 ≤ M ∧ ηh ∈ Ioc 0 R.η₀ ∧ ∀ η ∈ Ioc (0:ℝ) ηh,
        ∃ A : NormalizedInput.{0,0} E.setup (R.signedNumbers.cu / √20) E.Cext M η,
          Nonempty (Terminal.Bounds.{0,0,z,z,v,w} A)) :
    Nonempty Main.Preparation.{u,v,w,z,0,0} := by
  obtain ⟨I,-⟩ := exists_initial
  obtain ⟨P,hP,-⟩ := exists_lowParameters.{0} I
  obtain ⟨Q,-⟩ := exists_angularParameters P hP one_pos
  obtain ⟨E,θ,hθ,B,-,hF⟩ := exists_fields_fixed Q
  obtain ⟨ηerr,hη,CTP,-,KR,hK,hE⟩ := prefix_errors.{0} E
  have hT := Q.tolerances_admissible hθ hη hK hF fun F h => (hE F h).2.2.1
  obtain ⟨R,-,-,h₁,h₂⟩ := P.exists_numbers hT
  obtain ⟨M,ηh,hM,hh,hA⟩ := hterm I.field R
  obtain ⟨-,-,-,⟨W,-⟩,-⟩ := Final.registration.{u,v,w,z,0,0} I.field
    (terminal_factor R.signedNumbers).2 hM ⟨hh.1,hh.2.trans (h₁.trans h₂)⟩ hA
  exact ⟨W⟩

end Curvature.Preparation
