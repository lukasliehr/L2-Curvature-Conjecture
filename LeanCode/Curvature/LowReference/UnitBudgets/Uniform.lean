import Curvature.LowReference.UnitBudgets.Result

/-!
# Bounds on all provisional products of one signed datum

For the callers of `st:fd180-6:budgets`. The sizes `P_j(Σ_0)` of a provisional product are the sizes
`P_j(ℝ³,z♯)` of the unsigned rescaled pair, see `st:fd180-6:input`. Hence the numbers
`B_j = U_j(m + P_j(ℝ³,z♯))` and `H = B_1` depend only on the signed datum. On every provisional
product of it one has the half bounds at S together with `‖k(t)‖_{L^∞(Σ_t)} ≤ H` and
`P_j(Σ_t) ≤ B_j` for `0 ≤ t ≤ S`. These are the hypotheses of `st:fd180-6:attain`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord.NumericalRecord

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Initial.Annulus (Parameters)
open LowReference.Selected (SignedDatum referenceValue)
open LowReference.SignedInput (sharpSize)
open Restart.GraphSlab (interval)
open Strategy (ReferenceLabel)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : UnitPreparation.{u} p} (R : NumericalRecord P)

/-- `B_j = U_j(m + P_j(ℝ³,z♯))`. The number depends only on the signed datum and on `U_j`. -/
def leafBound (U : ℕ → ℝ) (Y : SignedDatum A R.signedNumbers) (j : ℕ) : ℝ :=
  (ENNReal.ofReal (U j) * (ENNReal.ofReal Y.m + sharpSize Y.datum j)).toReal

theorem leafBound_nonneg (U : ℕ → ℝ) (Y : SignedDatum A R.signedNumbers) (j : ℕ) :
    0 ≤ R.leafBound U Y j := ENNReal.toReal_nonneg

/-- The right-hand side of the bound of order j on a provisional product is `B_j`. -/
theorem leafBound_eq (U : ℕ → ℝ) {Y : SignedDatum A R.signedNumbers}
    {hY : Y.Prepared P.common.cap.input} {S : ℝ} (V : Y.ProvisionalProduct.{u} hY S) (j : ℕ) :
    ENNReal.ofReal (U j) * (ENNReal.ofReal Y.m +
      V.product.development.leafSize ⟨0,(interval V.product.positive).zero⟩ j) =
        ENNReal.ofReal (R.leafBound U Y j) := by
  obtain ⟨h₁,h₂⟩ := R.datum_sizes Y hY V.product j
  rw [h₂]
  rw [h₂] at h₁
  exact (ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,h₁.ne⟩))).symm

/-- For a signed datum with `η ≤ C₀ρ` there are numbers H and `B_j`, chosen before every product,
such that every provisional product of the datum satisfies the hypotheses of
`st:fd180-6:attain`, here on the closed interval `[0,S]`. -/
theorem uniform_budgets : ∃ ρ ∈ Ioc (0:ℝ) 1, ∀ Y : SignedDatum A R.signedNumbers,
    Y.η ≤ P.C₀ * ρ → ∃ (H : ℝ) (B : ℕ → ℝ), 0 ≤ H ∧ (∀ j, 0 ≤ B j) ∧
      ∀ (hY : Y.Prepared P.common.cap.input) {S : ℝ} (V : Y.ProvisionalProduct.{u} hY S),
        (∀ j ∈ ReferenceLabel.all,
          referenceValue V.product.spacePhases V.product.positive le_rfl j ≤
            ENNReal.ofReal (ReferenceLabel.bound R.M Y.ε j / 2)) ∧
        V.product.distortion S ≤ ENNReal.ofReal (R.d / 2) ∧
        (letI : MeasurableSpace V.product.M := borel V.product.M
         haveI : BorelSpace V.product.M := ⟨rfl⟩
         ∀ s : interval V.product.positive,
          eLpNorm (V.product.development.secondLength s) ⊤ (V.product.development.volume s) ≤
            ENNReal.ofReal H) ∧
        ∀ (s : interval V.product.positive) (j : ℕ),
          V.product.development.leafSize s j ≤ ENNReal.ofReal (B j) := by
  obtain ⟨ρ,hρ,U,-,-,h⟩ := R.intrinsic_budgets
  refine ⟨ρ,hρ,fun Y hη => ⟨R.leafBound U Y 1,R.leafBound U Y,R.leafBound_nonneg U Y 1,
    R.leafBound_nonneg U Y,fun hY S V => ?_⟩⟩
  obtain ⟨D,H⟩ := h Y hη hY V
  exact ⟨H.values,H.distortion,fun s => (H.second s).trans_eq (R.leafBound_eq U V 1),
    fun s j => (H.leaves j s).trans_eq (R.leafBound_eq U V j)⟩

end Curvature.NormalRecord.NumericalRecord
