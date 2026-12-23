import Curvature.Terminal.UnitBounds.Datum
import Curvature.Terminal.UnitBounds.OrderArrays
import Curvature.Terminal.UnitBounds.OrderBounds

/-!
# All terminal orders of one provisional product

Steps 3 and 4 of `st:a21-terminal-packet:actual`, the numerical bounds. Take the export with the
sign `q = -1` of a provisional product of length one with the intrinsic budgets of its normalized
member. The two sums of `terminal:bounds` of the order `p` and the sum of the budgets of the
families for all the entries of `d^p B` are bounded by constants times `η + P_p♯` for `p ≥ 1` and by
constants times `η` for `p = 0`. The constants depend only on the numbers `U_j` and on `p`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Terminal.UnitBounds

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold
attribute [local instance] Time.Domain.charts Time.Domain.manifold

open Extension.Classical (Choices Setup)
open Initial.Annulus (Parameters)
open LowReference (LowEstimates whole)
open LowReference.ExportTransfer (Member)
open LowReference.Selected (SignedDatum SignedNumbers)
open LowReference.SignedInput (sharpSize)
open NormalRecord (NumericalRecord UnitPreparation)
open ProductSlab (leftOf)
open Recovery.AtomData (EntryIndex windowOf)
open Recovery.Budgets (EntryFamilies PrefixDatum)
open Registration (NormalizedInput)

variable {c : Choices} {s : Setup c}

/-! ### The right sides -/

section Majorant

variable {q : SignedNumbers} (Y : SignedDatum s q)

/-- `𝔇_0 = η` and `𝔇_j = η + P_j♯` for `j ≥ 1`. -/
def signedMajorant (n : ℕ) : ℝ≥0∞ :=
  if n = 0 then ENNReal.ofReal Y.η else ENNReal.ofReal Y.η + sharpSize Y.datum n

theorem signedMajorant_positive {n : ℕ} (hn : 1 ≤ n) :
    signedMajorant Y n = ENNReal.ofReal Y.η + sharpSize Y.datum n :=
  if_neg (Nat.one_le_iff_ne_zero.mp hn)

theorem signedMajorant_eq {η : ℝ} (hη : η ∈ Ioc 0 q.η₀) (z : Domain s (q.cu / √20) η) (b : Bool)
    {Cext M : ℝ} (A : NormalizedInput s (q.cu / √20) Cext M η) (n : ℕ) :
    signedMajorant (signedDatum q hη z b) n = majorant A z n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · exact (signedMajorant_positive _ hn).trans (majorant_sharp hη z b A hn).symm

theorem size_le_radius : Y.m ≤ Y.η := by
  have h₁ : (0:ℝ) < q.C₀ := q.positive.2.1
  have h₂ : (1:ℝ) ≤ q.C₀ := le_trans (by norm_num) q.C₀_le.1
  have h₃ := Y.scales.2.2.2.2.2.2.2
  have h₄ : 0 ≤ Y.m := (pos_of_mul_pos_right (h₃ ▸ Y.range.1) h₁.le).le
  rw [h₃]
  exact le_mul_of_one_le_left h₄ h₂

end Majorant

/-! ### The constants -/

/-- The constant of the two sums of the order n. -/
def orderBound (U : ℕ → ℝ) (n : ℕ) : ℝ := 4 * U 0 + orderConstant (U 0) (U n) n

/-- The constant `C_n` of `terminal:bounds`, also with the cost of the families. -/
def terminalConstant (U : ℕ → ℝ) (n : ℕ) : ℝ := orderBound U n + U n

section Constants

variable {U : ℕ → ℝ} (hU : ∀ j, 1 ≤ U j) (n : ℕ)
include hU

theorem orderConstant_nonneg : 0 ≤ orderConstant (U 0) (U n) n := by
  have h₀ := zero_le_one.trans (hU 0)
  have h₁ := zero_le_one.trans (hU n)
  have h₂ := entryCount_nonneg n
  unfold orderConstant
  positivity

theorem orderBound_nonneg : 0 ≤ orderBound U n :=
  add_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (hU 0))) (orderConstant_nonneg hU n)

theorem one_le_terminalConstant : 1 ≤ terminalConstant U n :=
  (hU n).trans (le_add_of_nonneg_left (orderBound_nonneg hU n))

end Constants

/-! ### The estimates -/

section Product

variable {p : Parameters s} {P : UnitPreparation.{0} p} {R : NumericalRecord P} {U : ℕ → ℝ}
  {Y : SignedDatum s R.signedNumbers} {hY : Y.Prepared P.common.cap.input}
  {V : Y.ProvisionalProduct.{0} hY 1} {D : PrefixDatum.{0} R.prefixConstants 1}
  (B : R.UnitBudgets U V D)
include B

/-- `D_n(0) = m + P_n♯ ≤ 𝔇_n` for `n ≥ 1`. -/
theorem leftSize_le {n : ℕ} (hn : 1 ≤ n) : leftSize D n ≤ signedMajorant Y n := by
  have h : leftSize D n = ENNReal.ofReal Y.m + sharpSize Y.datum n := by
    rw [leftSize,B.size.2]
    exact (B.cuts (whole D.framed) n).trans
      (congrArg (ENNReal.ofReal Y.m + ·) (R.datum_sizes Y hY V.product n).2)
  rw [h,signedMajorant_positive Y hn]
  exact add_le_add_left (ENNReal.ofReal_le_ofReal (size_le_radius Y)) _

theorem member_low : LowEstimates D.framed D.entries D.faces (U 0)
    (R.prefixConstants.M * D.ε) := by
  rw [B.size.2]
  exact B.low

/-- The first sum of `terminal:bounds` without the spectral cost, for every order `n ≥ 0`. -/
theorem primary_le (hU : ∀ j, 1 ≤ U j) (hM : Member V.product D.framed D.entries) (n : ℕ) :
    Orders.primary (V.product.exported true) n ≤
      ENNReal.ofReal (orderBound U n) * signedMajorant Y n := by
  refine (primary_transfer hM n).trans (iSup_le fun t => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (primary_zero B.low t).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
      (ENNReal.ofReal_le_ofReal (size_le_radius Y)))
    exact le_add_of_nonneg_right (orderConstant_nonneg hU 0)
  · obtain ⟨E⟩ := B.entries
    refine (primary_positive (member_low B) (B.budgets E).1 hn (zero_le_one.trans (hU n))
      t).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (leftSize_le B hn))
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (zero_le_one.trans (hU 0)))

/-- The second sum of `terminal:bounds` for every order `n ≥ 1`. -/
theorem secondary_le (hU : ∀ j, 1 ≤ U j) (hM : Member V.product D.framed D.entries) {n : ℕ}
    (hn : 1 ≤ n) : Orders.secondary (V.product.exported true) n ≤
      ENNReal.ofReal (orderBound U n) * signedMajorant Y n := by
  obtain ⟨E⟩ := B.entries
  refine (secondary_transfer hM n).trans (iSup_le fun t => ?_)
  refine (secondary_positive (member_low B) (B.budgets E).1 hn (zero_le_one.trans (hU n))
    t).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (leftSize_le B hn))
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (zero_le_one.trans (hU 0)))

/-! ### The budgets of the families -/

omit B in
/-- The budget of the family of one entry of `d^j B` on the whole product. -/
def familyBudget (E : EntryFamilies D) (j : ℕ) (a : EntryIndex j) : ℝ≥0∞ :=
  ENNReal.ofReal (D.short.data.signedBudget (windowOf (whole D.framed) zero_lt_one)
    (leftOf (windowOf (whole D.framed) zero_lt_one) (E.y j a))
    ((E.versions j).G (whole D.framed) zero_lt_one a))

/-- The families of the order zero cost at most `U₀m`. -/
theorem families_zero (E : EntryFamilies D) :
    ∑ a, familyBudget E 0 a ≤ ENNReal.ofReal (U 0 * Y.m) := by
  have h := (B.budgets E).1.zero_fields (whole D.framed) zero_lt_one
  rw [B.size.2] at h
  refine ((B.budgets E).1.budgets 0 (whole D.framed) zero_lt_one).symm.trans_le (le_trans ?_ h)
  exact le_add_right le_add_self

/-- The families of the order n cost at most `U_n 𝔇_n`. -/
theorem families_le (hU : ∀ j, 1 ≤ U j) (E : EntryFamilies D) (n : ℕ) :
    ∑ a, familyBudget E n a ≤ ENNReal.ofReal (U n) * signedMajorant Y n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (families_zero B E).trans ?_
    rw [ENNReal.ofReal_mul (zero_le_one.trans (hU 0))]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (size_le_radius Y)) _
  · have h := ((B.budgets E).1.orders n hn (whole D.framed) zero_lt_one).fields
    refine ((B.budgets E).1.budgets n (whole D.framed) zero_lt_one).symm.trans_le
      (le_trans ?_ (h.trans (mul_le_mul_right (leftSize_le B hn) _)))
    exact le_add_right le_add_self

/-- The first sum of `terminal:bounds` with the cost of the families, at the constant `C_n`. -/
theorem primary_families_le (hU : ∀ j, 1 ≤ U j) (hM : Member V.product D.framed D.entries)
    (E : EntryFamilies D) (n : ℕ) :
    Orders.primary (V.product.exported true) n + ∑ a, familyBudget E n a ≤
      ENNReal.ofReal (terminalConstant U n) * signedMajorant Y n := by
  refine (add_le_add (primary_le B hU hM n) (families_le B hU E n)).trans_eq ?_
  rw [terminalConstant,ENNReal.ofReal_add (orderBound_nonneg hU n) (zero_le_one.trans (hU n)),
    add_mul]

theorem secondary_terminal_le (hU : ∀ j, 1 ≤ U j) (hM : Member V.product D.framed D.entries)
    {n : ℕ} (hn : 1 ≤ n) : Orders.secondary (V.product.exported true) n ≤
      ENNReal.ofReal (terminalConstant U n) * signedMajorant Y n :=
  (secondary_le B hU hM hn).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (zero_le_one.trans (hU n)))) _)

end Product

end Curvature.Terminal.UnitBounds
