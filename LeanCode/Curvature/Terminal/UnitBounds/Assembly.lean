import Curvature.Terminal.Bounds
import Curvature.Terminal.UnitBounds.Witness

/-!
# The signed input of the exports

The assembly of `st:a21-terminal-packet:actual`. For every joined pair of the domain at the size η
take one provisional product for each of the two signs. Their exports give the signed input, and the
export with the sign -1 gives all the orders of `terminal:bounds`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Terminal.UnitBounds

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold
attribute [local instance] Time.Domain.charts Time.Domain.manifold

open Extension.Classical (Choices ReferenceData Setup)
open Initial.Annulus (Parameters)
open LowReference.Selected (SignedDatum)
open NormalRecord (NumericalRecord UnitPreparation)
open Registration (NormalizedInput SignedReference UnitPhase UnitSlab UnitTime.sign joined)

variable {c : Choices} {s : Setup c} {p : Parameters s} {P : UnitPreparation.{0} p}

/-! ### The two products of a joined pair -/

/-- The last sentence of `st:a21-terminal-packet:actual` at a joined pair z. There are one reference
datum with the joined fields z and one provisional product of length one for each of the two signs,
and the two members of the signed input at z are their exports with their phases. All the orders of
`terminal:bounds` are stated for the member with the sign -1. -/
def FromProducts (R : NumericalRecord P) {Cext M η : ℝ}
    (A : NormalizedInput.{0,0} s (R.signedNumbers.cu / √20) Cext M η)
    (z : Domain s (R.signedNumbers.cu / √20) η) : Prop :=
  ∃ Y : Bool → SignedDatum s R.signedNumbers,
    (∀ b, (Y b).η = η ∧ (Y b).sign.val = UnitTime.sign b ∧ joined (Y b).datum = z.val) ∧
    (Y false).datum = (Y true).datum ∧
    ∃ (hY : ∀ b, (Y b).Prepared P.common.cap.input)
      (V : ∀ b, (Y b).ProvisionalProduct.{0} (hY b) 1),
      (⟨(A.assign z).plus.R,(A.assign z).plus.phases⟩ :
        Σ S : UnitSlab.{0} false, Fin 2 → UnitPhase S) =
          ⟨(V false).product.exported false,(V false).product.exportedPhases false⟩ ∧
      (⟨(A.assign z).minus.R,(A.assign z).minus.phases⟩ :
        Σ S : UnitSlab.{0} true, Fin 2 → UnitPhase S) =
          ⟨(V true).product.exported true,(V true).product.exportedPhases true⟩

/-! ### The signed input -/

section Input

variable {R : NumericalRecord P} {U : ℕ → ℝ} {Cca M Cext η : ℝ}
  (hη : η ∈ Ioc 0 R.signedNumbers.η₀)
  (T : ∀ (z : Domain s (R.signedNumbers.cu / √20) η) (b : Bool),
    MemberData R U Cca (signedDatum R.signedNumbers hη z b) b)
  (hU : ∀ j, 1 ≤ U j) (hC : 1 ≤ Cca) (hM : 4 * (R.parameters.Cph + Cca + U 0) ≤ M)

include hU hC hM in
theorem one_le_multiplier : 1 ≤ M := by
  linarith [hU 0,R.parameters.two_le_Cph]

/-- The signed input of the exports, with the normalized potentials of the same exports. -/
def signedInput (hCext : 1 ≤ Cext)
    (low : ∀ D : ReferenceData s, (joined D).size ≤ ENNReal.ofReal Cext * D.input.δ) :
    NormalizedInput.{0,0} s (R.signedNumbers.cu / √20) Cext M η :=
  SignedReference.normalized
    { factor := (cap_factor R.signedNumbers).1
      extensionConstant := hCext
      comparison := one_le_multiplier hU hC hM
      size := ⟨hη.1,hη.2.trans R.signedNumbers.range.2⟩
      low := low
      assign := fun z => ⟨(T z false).witness hU hC hM,(T z true).witness hU hC hM⟩
      valid := fun D h =>
        let z : Domain s (R.signedNumbers.cu / √20) η := ⟨joined D,⟨⟨D,rfl⟩,h⟩⟩
        ⟨(T z false).witness_for hU hC hM rfl (Domain.joined_selected z).symm,
          (T z true).witness_for hU hC hM rfl (Domain.joined_selected z).symm⟩ }

variable (hCext : 1 ≤ Cext)
  (low : ∀ D : ReferenceData s, (joined D).size ≤ ENNReal.ofReal Cext * D.input.δ)

theorem signedInput_products (z : Domain s (R.signedNumbers.cu / √20) η) :
    FromProducts R (signedInput hη T hU hC hM hCext low) z :=
  ⟨fun b => signedDatum R.signedNumbers hη z b,
    fun b => signedDatum_fields hη z b,rfl,fun b => (T z b).hY,fun b => (T z b).V,rfl,rfl⟩

/-- All fields of `terminal:bounds` on the signed input, at the constants `C_n` of the budgets. -/
def terminalBounds.{m,n,f,l} {b L : ℕ → ℝ} (hb : ∀ n, 1 ≤ b n) (hL : ∀ n, 1 ≤ L n)
    (hf : ∀ (z : Domain s (R.signedNumbers.cu / √20) η) (j : ℕ),
      majorant (signedInput hη T hU hC hM hCext low) z j < ⊤)
    (hc : CapBounds.{0,0,m,n,f,l} (signedInput hη T hU hC hM hCext low) b L) :
    Bounds.{0,0,m,n,f,l} (signedInput hη T hU hC hM hCext low) where
  b := b
  L := L
  C := terminalConstant U
  one_b := hb
  one_L := hL
  one_C := one_le_terminalConstant hU
  finite := hf
  cap := hc
  spectra z := (T z true).spectra hU hC hM
  primary z n := ((T z true).primary_bound hU hC hM n).trans_eq
    (congrArg (ENNReal.ofReal (terminalConstant U n) * ·) (signedMajorant_eq hη z true _ n))
  secondary z n hn := ((T z true).secondary_bound hU hC hM hn).trans_eq
    (congrArg (ENNReal.ofReal (terminalConstant U n) * ·) (signedMajorant_eq hη z true _ n))

end Input

end Curvature.Terminal.UnitBounds
