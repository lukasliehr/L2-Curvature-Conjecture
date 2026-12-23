import Curvature.LowReference.UnitBudgets.Uniform
import Curvature.Terminal.ReferenceCrossing.Unit
import Curvature.Terminal.UnitSystem.CapItem

/-!
# The two products of a joined pair

Step 1 of `st:a21-terminal-packet:actual`. Put `c_h = c_u/√20`. A joined pair with `d_e ≤ c_h η` has
`d_b ≤ √10 d_e ≤ c_u η/√2`. Its selected reference datum therefore is a signed datum of the size η
at the numbers of the record for both signs. The numbers `B_0 = U_0 m`, `B_j = U_j(m + P_j♯)` and
`H = U_1(m + P_1♯)` depend only on the joined pair and η, and they bound every provisional product
of both data. Hence each sign has a selected product on `[0,T]` with `1 < T ≤ 2`, and its
restriction to `[0,1]` is provisional with the half bounds at all times, both ends included.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.UnitBounds

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Extension.Classical (Choices ReferenceData Setup matrixField)
open Extension.DatumNorms (bufferSize datumSize datum_norms)
open Initial.Annulus (Parameters)
open LowReference.Selected (SelectedProduct SignedDatum SignedNumbers)
open LowReference.SignedInput (sharpSize)
open NormalRecord (NumericalRecord UnitPreparation)
open Recovery.Budgets (PrefixDatum)
open ReferenceCrossing (HalfBounds Improved closed_unit_interval)
open Registration (NormalizedInput UnitTime.sign joined)
open UnitSystem (joined_size joined_smooth)

variable {c : Choices} {s : Setup c}

section Pair

variable (q : SignedNumbers)

theorem cu_le : q.cu ≤ 1 := by
  obtain ⟨h₁,h₂,h₃,-⟩ := q.positive
  rw [SignedNumbers.cu,div_le_one (mul_pos (mul_pos h₁ h₂) h₃)]
  have h₄ : (1:ℝ) ≤ q.Cprep := le_trans (by norm_num) q.Cprep_le.1
  have h₅ : (1:ℝ) ≤ q.C₀ := le_trans (by norm_num) q.C₀_le.1
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₄ h₅) q.one_le

/-- `0 < c_h ≤ 1/2` for `c_h = c_u/√20`. -/
theorem cap_factor : q.cu / √20 ∈ Ioc (0:ℝ) (1/2) := by
  have h₁ : (2:ℝ) ≤ √20 := (Real.le_sqrt' two_pos).mpr (by norm_num)
  have h₂ : (0:ℝ) < √20 := two_pos.trans_le h₁
  refine ⟨div_pos q.positive.2.2.2 h₂,(div_le_iff₀ h₂).mpr ?_⟩
  linarith [cu_le q]

/-- `d_b ≤ √10 d_e ≤ aη/√2` for `d_e ≤ aη/√20`. -/
theorem buffer_size (D : ReferenceData s) {a η : ℝ}
    (h : (joined D).size ≤ ENNReal.ofReal (a / √20 * η)) :
    datumSize bufferSize (matrixField D.g) (matrixField D.k) 0 ≤ ENNReal.ofReal (a * η / √2) := by
  obtain ⟨hg,hk⟩ := joined_smooth D
  obtain ⟨-,-,h₁,h₂⟩ := datum_norms hg hk 0
  rw [h₂,joined_size] at h₁
  refine h₁.trans ((mul_le_mul_right h _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  have h₃ : √20 = √(10:ℕ) * √2 := by
    rw [← Real.sqrt_mul (by positivity)]
    norm_num
  have h₄ : √((10:ℕ):ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [h₃]
  field_simp

/-- The signed datum of a joined pair of the domain at the size η, for each of the two signs. The
reference datum is the same for both signs. -/
def signedDatum {η : ℝ} (hη : η ∈ Ioc 0 q.η₀) (z : Domain s (q.cu / √20) η) (b : Bool) :
    SignedDatum s q where
  η := η
  range := hη
  sign := ⟨UnitTime.sign b,by cases b <;> simp [UnitTime.sign]⟩
  datum := Domain.selected z
  size := (buffer_size _ (Domain.selected_size z)).trans (ENNReal.ofReal_le_ofReal
    (div_le_self (mul_nonneg q.positive.2.2.2.le hη.1.le)
      (Real.one_le_sqrt.mpr one_le_two)))

variable {q} {η : ℝ} (hη : η ∈ Ioc 0 q.η₀) (z : Domain s (q.cu / √20) η) (b : Bool)

theorem signedDatum_fields : (signedDatum q hη z b).η = η ∧
    (signedDatum q hη z b).sign.val = UnitTime.sign b ∧
    joined (signedDatum q hη z b).datum = z.val :=
  ⟨rfl,rfl,Domain.joined_selected z⟩

/-- The majorant `𝔇_j = η + P_j♯` for `j ≥ 1`, with the sizes of the unsigned rescaled pair. -/
theorem majorant_sharp {Cext M : ℝ} (A : NormalizedInput s (q.cu / √20) Cext M η) {j : ℕ}
    (hj : 0 < j) : majorant A z j =
      ENNReal.ofReal η + sharpSize (signedDatum q hη z b).datum j :=
  majorant_positive A z hj

end Pair

/-! ### The products of length one -/

section Products

universe u

variable {p : Parameters s}

/-- The numbers ρ and `U_j` of `st:fd180-6:budgets` for a numerical record. -/
structure RecordBudgets {P : UnitPreparation.{u} p} (R : NumericalRecord P) (ρ : ℝ)
    (U : ℕ → ℝ) : Prop where
  range : ρ ∈ Ioc (0:ℝ) 1
  one_le : ∀ j, 1 ≤ U j
  zero_le_one : U 0 ≤ U 1
  budgets : ∀ Y : SignedDatum s R.signedNumbers, Y.η ≤ P.C₀ * ρ →
    ∀ (hY : Y.Prepared P.common.cap.input) {S : ℝ} (V : Y.ProvisionalProduct.{u} hY S),
      ∃ D : PrefixDatum.{0} R.prefixConstants S, R.UnitBudgets U V D

theorem exists_budgets {P : UnitPreparation.{u} p} (R : NumericalRecord P) :
    ∃ (ρ : ℝ) (U : ℕ → ℝ), RecordBudgets R ρ U := by
  obtain ⟨ρ,h₁,U,h₂,h₃,h₄⟩ := R.intrinsic_budgets
  exact ⟨ρ,U,h₁,h₂,h₃,h₄⟩

/-- The estimates of step 1 on every provisional product, with the finite numbers
`B_j = U_j(m + P_j♯)` and `H = B_1`, which are fixed before the product. -/
theorem RecordBudgets.improved {P : UnitPreparation.{u} p} {R : NumericalRecord P} {ρ : ℝ}
    {U : ℕ → ℝ} (h : RecordBudgets R ρ U) {Y : SignedDatum s R.signedNumbers}
    (hη : Y.η ≤ P.C₀ * ρ) {hY : Y.Prepared P.common.cap.input} {S : ℝ}
    (V : Y.ProvisionalProduct.{u} hY S) :
    Improved V (R.leafBound U Y 1) (R.leafBound U Y) := by
  obtain ⟨D,H⟩ := h.budgets Y hη hY V
  exact ⟨H.values,H.distortion,fun s _ => (H.second s).trans_eq (R.leafBound_eq U V 1),
    fun s _ j => (H.leaves j s).trans_eq (R.leafBound_eq U V j)⟩

/-- For `η ≤ C₀ρ` a signed datum has a selected product on `[0,T]` with `1 < T ≤ 2` whose
restriction V to `[0,1]` is provisional. It has the half bounds at all times of `[0,1]` and the
intrinsic budgets of one datum of `st:fd179-1:prefix`. -/
theorem RecordBudgets.unit_product {P : UnitPreparation.{0} p} {R : NumericalRecord P} {ρ : ℝ}
    {U : ℕ → ℝ} (h : RecordBudgets R ρ U) {Y : SignedDatum s R.signedNumbers}
    (hη : Y.η ≤ P.C₀ * ρ) (hY : Y.Prepared P.common.cap.input) :
    ∃ V : Y.ProvisionalProduct.{0} hY 1,
      (∃ (T : ℝ) (W : SelectedProduct.{0} P.common.cap.buffer (Y.prepared hY) T) (h₁ : 1 < T),
        T ≤ 2 ∧ V.product = W.restrict one_pos h₁.le) ∧
      (∀ r ∈ Icc (0:ℝ) 1, HalfBounds V.product R.M Y.ε R.d r) ∧
      ∃ D : PrefixDatum.{0} R.prefixConstants 1, R.UnitBudgets U V D := by
  obtain ⟨T,W,h₁,hT,hW,hH⟩ := closed_unit_interval R Y hY (R.leafBound_nonneg U Y 1)
    (R.leafBound_nonneg U Y) (fun V => h.improved hη V)
  let V : Y.ProvisionalProduct.{0} hY 1 := ⟨W.restrict one_pos h₁.le,hW⟩
  exact ⟨V,⟨T,W,h₁,hT,rfl⟩,hH,h.budgets Y hη hY V⟩

end Products

end Curvature.Terminal.UnitBounds
