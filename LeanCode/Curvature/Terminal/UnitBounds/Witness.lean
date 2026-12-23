import Curvature.Terminal.UnitBounds.Families
import Curvature.Terminal.UnitBounds.ForwardRecord
import Curvature.Terminal.UnitBounds.Signed
import Curvature.Terminal.UnitBounds.TerminalOrders

/-!
# The signed witness of one provisional product

Steps 2 and 4 of `st:a21-terminal-packet:actual`. A provisional product of length one of a signed
datum, with the intrinsic budgets of its normalized member, the bounds of the export and one class
for every mixed entry, gives a signed witness at the size η. It belongs to every reference datum
with the same joined fields. All orders of the terminal member use the same export, the same phases
and the same classes.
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
open LowReference.ExportTransfer (Member)
open LowReference.Selected (SignedDatum SignedNumbers)
open NormalRecord (NumericalRecord UnitPreparation)
open Recovery.Budgets (EntryFamilies PrefixDatum)
open ReferenceCrossing (HalfBounds)
open Registration (SignedWitness UnitTime.sign joined)
open Registration.Prefix (Labels.sources)

variable {c : Choices} {s : Setup c} {p : Parameters s} {P : UnitPreparation.{0} p}

/-- One provisional product V of length one of the signed datum Y with the half bounds at all times,
the intrinsic budgets of its normalized member D and one choice of the families. For the export with
the sign b it has the bounds of `st:fd180-6:geometry` and `st:fd180-7:cartan` at the size η and the
classes of `st:fd180-6:transport` for all the entries of `d^j B`, `j ≥ 0`. -/
structure MemberData (R : NumericalRecord P) (U : ℕ → ℝ) (Cca : ℝ)
    (Y : SignedDatum s R.signedNumbers) (b : Bool) where
  hY : Y.Prepared P.common.cap.input
  V : Y.ProvisionalProduct.{0} hY 1
  half : ∀ r ∈ Icc (0:ℝ) 1, HalfBounds V.product R.M Y.ε R.d r
  D : PrefixDatum.{0} R.prefixConstants 1
  budgets : R.UnitBudgets U V D
  member : Member V.product D.framed D.entries
  E : EntryFamilies D
  geometry : (V.product.exported b).GeometryBounds (V.product.exportedPhases b) R.parameters.Cph Y.η
  cartan : (V.product.exported b).CartanBounds Cca Y.η
  classes : EntryClasses (V.product.exported b) (V.product.exportedPhases b) (familyBudget E)

namespace MemberData

variable {R : NumericalRecord P} {U : ℕ → ℝ} {Cca M : ℝ} {Y : SignedDatum s R.signedNumbers}

section Signs

variable {b : Bool} (T : MemberData R U Cca Y b) (hU : ∀ j, 1 ≤ U j) (hC : 1 ≤ Cca)
  (hM : 4 * (R.parameters.Cph + Cca + U 0) ≤ M)

/-- The signed witness of the export at `M ≥ 4(C_ph + C_ca + U₀)`. The labels are the ones of
`st:fd180-6:labels`, and the classes of the order zero give signed field (4). -/
def witness : SignedWitness.{0,0} b M Y.η where
  R := T.V.product.exported b
  phases := T.V.product.exportedPhases b
  bounds := signed_bounds T.geometry T.cartan hC (by linarith [hU 0])
  sources := Labels.sources (T.V.product.exportedPhases b)
  atoms := T.classes.atoms ((families_zero T.budgets T.E).trans (ENNReal.ofReal_le_ofReal (by
    have h₁ := T.geometry.constant
    have h₂ := hU 0
    exact (mul_le_mul_of_nonneg_left (size_le_radius Y) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) Y.range.1.le))))
  comparable _ := signed_comparable T.geometry (by linarith [hU 0,T.geometry.constant])

theorem witness_fields : (T.witness hU hC hM).R = T.V.product.exported b ∧
    HEq (T.witness hU hC hM).phases (T.V.product.exportedPhases b) := ⟨rfl,HEq.rfl⟩

/-- The witness is a forward development with the cap of every reference datum which has the joined
fields of Y. -/
theorem witness_for (hb : UnitTime.sign b = Y.sign.val) {D₀ : ReferenceData s}
    (hD : joined D₀ = joined Y.datum) : (T.witness hU hC hM).For D₀ :=
  have h := exported_record T.V hb hD
  ⟨h.1,h.2⟩

end Signs

/-! ### The terminal member -/

section Terminal

variable (T : MemberData R U Cca Y true) (hU : ∀ j, 1 ≤ U j) (hC : 1 ≤ Cca)
  (hM : 4 * (R.parameters.Cph + Cca + U 0) ≤ M)

/-- The representations of all orders on the terminal member. -/
def spectra : Spectra (T.witness hU hC hM) := T.classes.spectra (W := T.witness hU hC hM)

theorem spectra_cost (n : ℕ) :
    (T.spectra hU hC hM).cost n = ∑ a, familyBudget T.E n a :=
  T.classes.spectra_cost (W := T.witness hU hC hM) n

/-- The representations of the order zero are the ones of signed field (4). -/
theorem spectra_zero (k : Spatial) (u v : Slot) :
    (T.spectra hU hC hM).coeff 0 Fin.elim0 k u v = (T.witness hU hC hM).atoms.coeff k u v := rfl

theorem primary_bound (n : ℕ) :
    Orders.primary (T.witness hU hC hM).R n + (T.spectra hU hC hM).cost n ≤
      ENNReal.ofReal (terminalConstant U n) * signedMajorant Y n := by
  rw [spectra_cost]
  exact primary_families_le T.budgets hU T.member T.E n

theorem secondary_bound {n : ℕ} (hn : 1 ≤ n) : Orders.secondary (T.witness hU hC hM).R n ≤
    ENNReal.ofReal (terminalConstant U n) * signedMajorant Y n :=
  secondary_terminal_le T.budgets hU T.member hn

end Terminal

end MemberData

end Curvature.Terminal.UnitBounds
