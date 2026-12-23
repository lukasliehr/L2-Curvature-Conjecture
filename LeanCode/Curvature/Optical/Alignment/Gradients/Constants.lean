import Curvature.Optical.Alignment.ComponentBound
import Curvature.Optical.Alignment.Gradients.Coefficient
import Curvature.Optical.Alignment.Gradients.Row

/-!
# The constants of the component gradients

The constants of Lemma `st:fd115-3:gradients` for both regimes. They depend on K, on Λ and on the
constant F of the half-order traces of a list with two slots, which itself depends on K only. The
cut coefficients are multipliers of norm `coefficientCost`, and eighteen products of two such
coefficients with a list of size M give an entry of the gradient.
-/

open MeasureTheory Module Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open AngularCutoff.Translated (graphConstant)
open Sharp (Cutoff)
open Sharp.Frame (ListSpace Word)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ F : ℝ}

/-- The constant of the derivatives of `ΠE_i` and `N^i`. -/
def turnConstant (K F : ℝ) : ℝ :=
  traceCost (Fin 3 × Fin 3 × Fin 3) (K^5) * (2*K) + 2 * (F * K)

/-- The common bound of the coefficients of the component gradients. -/
def coefficientSize (K F : ℝ) : ℝ := 2*K + 1 + componentConstant K + turnConstant K F

/-- The common multiplier bound of the cut coefficients. -/
def coefficientCost (K Λ F : ℝ) : ℝ :=
  (cutEntryCost K Λ 0 + cutEntryCost K Λ 1) * coefficientSize K F

theorem turnConstant_nonneg (hK : 1 ≤ K) (hF : 0 ≤ F) : 0 ≤ turnConstant K F := by
  have hK₀ := zero_lt_one.trans_le hK
  have h₁ := traceCost_nonneg (Fin 3 × Fin 3 × Fin 3) (K := K^5) (by positivity)
  unfold turnConstant
  positivity

theorem componentConstant_nonneg (hK : 1 ≤ K) : 0 ≤ componentConstant K := by
  have hK₀ := zero_lt_one.trans_le hK
  have h₁ := traceCost_nonneg (Fin 3 × Fin 3 × Fin 3) (K := K^5) (by positivity)
  unfold componentConstant
  positivity

theorem cutEntryCost_nonneg (hK : 0 ≤ K) (hG : 0 ≤ graphConstant K Λ) (r : ℕ) :
    0 ≤ cutEntryCost K Λ r := add_nonneg zero_le_one (entryCost_nonneg hK hG r)

/-- The bounds of the four coefficients are below the common one. -/
theorem coefficient_sizes (hK : 1 ≤ K) (hF : 0 ≤ F) (hG : 0 ≤ graphConstant K Λ) :
    0 ≤ coefficientCost K Λ F ∧
    cutEntryCost K Λ 0 * (K + componentConstant K) ≤ coefficientCost K Λ F ∧
    cutEntryCost K Λ 0 * (1 + turnConstant K F) ≤ coefficientCost K Λ F ∧
    cutEntryCost K Λ 1 * (K + K) ≤ coefficientCost K Λ F ∧
    cutEntryCost K Λ 1 * (1 + turnConstant K F) ≤ coefficientCost K Λ F := by
  have hK₀ := zero_le_one.trans hK
  have h₁ := turnConstant_nonneg hK hF
  have h₂ := componentConstant_nonneg hK
  have h₃ := cutEntryCost_nonneg (Λ := Λ) hK₀ hG 0
  have h₄ := cutEntryCost_nonneg (Λ := Λ) hK₀ hG 1
  have hs {a x : ℝ} (ha : 0 ≤ a) (hb : a ≤ cutEntryCost K Λ 0 + cutEntryCost K Λ 1)
      (hx : 0 ≤ x) (hy : x ≤ coefficientSize K F) : a * x ≤ coefficientCost K Λ F :=
    mul_le_mul hb hy hx (add_nonneg h₃ h₄)
  have h₅ : 0 ≤ coefficientSize K F := by
    unfold coefficientSize
    positivity
  refine ⟨mul_nonneg (add_nonneg h₃ h₄) h₅,?_,?_,?_,?_⟩
  · exact hs h₃ (le_add_of_nonneg_right h₄) (by positivity)
      (by unfold coefficientSize; linarith)
  · exact hs h₃ (le_add_of_nonneg_right h₄) (by positivity)
      (by unfold coefficientSize; linarith)
  · exact hs h₄ (le_add_of_nonneg_left h₃) (by positivity)
      (by unfold coefficientSize; linarith)
  · exact hs h₄ (le_add_of_nonneg_left h₃) (by positivity)
      (by unfold coefficientSize; linarith)

/-- The block bound of a cut component gradient whose coefficients have size k and whose lists have
size M. -/
def gradientCost (k M : ℝ) : ℝ := 2 * (18 * (rowFactor k * M))

/-- The list of a gradient from its two entries. -/
theorem gradient_entries {C : Cutoff} {S k M η : ℝ} (hk : 0 ≤ k) {f : ℝ × R₂ → ListSpace (0+1)}
    (h : ∀ a : Fin 2, BlockBound C S (fun z => f z fun _ => a)
      (18 * (ENNReal.ofReal (rowFactor k) * ENNReal.ofReal (M * η)))) :
    BlockBound C S f (ENNReal.ofReal (gradientCost k M * η)) := by
  have h₁ : BlockBound C S f _ := BlockBound.of_entries fun w => (h (w 0)).congr fun t _ y =>
    congrArg (f (t,y)) (funext fun i => congrArg w (Subsingleton.elim (α := Fin 1) i 0))
  refine h₁.mono (le_of_eq ?_)
  have h₂ : (Fintype.card (Word (0+1)) : ℝ≥0∞) = ENNReal.ofReal 2 := by simp [Word]
  rw [h₂,← ENNReal.ofReal_mul (zero_le_one.trans (rowFactor_one_le hk)),
    show (18:ℝ≥0∞) = ENNReal.ofReal 18 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),gradientCost]
  congr 1
  ring

end Curvature.Optical.Alignment
