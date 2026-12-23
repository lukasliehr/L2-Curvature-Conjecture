import Curvature.Aggregation.PrefixData.FaceMagnitudes
import Curvature.Aggregation.PrefixData.Notation
import Curvature.Aggregation.PrefixData.SliceBounds

/-!
# First face coefficients and the bulk second form

`st:fd147-3:magnitudes`. On the selected prefix the ordinary bounds in transported labels with graph
metrics between `I₃/2` and `2I₃` control the nine coefficients `G_b, α_N, τ, χ, d, k_P, k₁, ζ, k` in
all own norms with exponent between two and six, the sections of `G_b` in `L⁴`, its two projected
derivatives, `k` in `L⁶(dV)` and `∇log n` in the supremum norm.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.Lapse (budgetFactor one_le_budgetFactor)
open Optical.NormalData (minus)
open Strategy.Provisional

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Lemma** `st:fd147-3:magnitudes`. The constant is chosen after the fields (1)–(3) and the
constant `C_o` of the ordinary bounds, and before the multipliers, the product and its labels. The
labels may be taken at any uniform bounds Λ of the same datum. Neither Λ nor the comparison D of the
remaining label charts enters the constant. The norms are the ones over the actual
faces and sections of `u_-`, with the derivatives of the projected connection. -/
theorem exists_magnitudes (C : BaseChoices p) (Co : ℝ) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε) {Λ D : ℝ} {h : UniformDatum X.T Λ}
      {L : PrefixLabels h X.orientation}, L.Comparison D →
        (∀ θ, (L.graphChart minus θ).Comparison 2) → OrdinaryBounds L Co X.record.q.η →
      (∀ (i : Fin 9) (q : ℝ≥0∞), 2 ≤ q → q ≤ 6 →
        ownNorm X.T univ q (fun p θ => coefficientLength X.phase θ i p) ≤
          ENNReal.ofReal (K * X.record.q.η)) ∧
      sectionNorm X.T univ 4 (fun p θ => slopeLength X.phase θ p) +
        (ownNorm X.T univ 2 (fun p θ => slopeScreen X.phase θ p) +
          ownNorm X.T univ 2 (fun p θ => slopeNull X.phase θ p)) +
        eLpNorm (secondLength X.T.slab) 6 (PhaseSlab.slabVolume X.T.slab) +
        (⨆ q ∈ Icc 0 X.S ×ˢ (univ : Set Space),
          ‖gradientLength X.T.slab (fun p => Real.log (X.T.slab.n p)) q‖ₑ) ≤
            ENNReal.ofReal (K * X.record.q.η) ∧
      coefficientSum X.T ≤ ENNReal.ofReal (K * X.record.q.η) := by
  obtain ⟨K₁,h₁,hF⟩ := exists_face_magnitudes le_rfl
  have hb := one_le_budgetFactor
  have hC := C.low.exterior.one_le_C
  set a : ℝ := K₁ * |Co| with ha
  have ha₀ : 0 ≤ a := by positivity
  refine ⟨3 * a + budgetFactor + 2 * C.low.exterior.C,by linarith,?_⟩
  intro μ ε X Λ D h L H hG B
  obtain ⟨f₁,f₂,f₃⟩ := hF H hG B
  obtain ⟨s₁,s₂⟩ := X.slice_bounds
  have hs := X.record.sizes
  have hm : X.record.q.m ≤ X.record.q.η := hs.2.2.2.2.1
  have hm₀ : 0 ≤ X.record.q.m := X.record.scale.1.le.trans hs.2.2.2.1
  have hη : 0 ≤ X.record.q.η := hm₀.trans hm
  set η := X.record.q.η with hη'
  have e₁ : ENNReal.ofReal (K₁ * (Co * η)) ≤ ENNReal.ofReal (a * η) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hη) (by linarith)
  have e₂ : eLpNorm (secondLength X.T.slab) 6 (PhaseSlab.slabVolume X.T.slab) ≤
      ENNReal.ofReal (budgetFactor * η) :=
    s₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm (by linarith)))
  have e₃ : (⨆ q ∈ Icc 0 X.S ×ˢ (univ : Set Space),
      ‖gradientLength X.T.slab (fun p => Real.log (X.T.slab.n p)) q‖ₑ) ≤
        ENNReal.ofReal (2 * C.low.exterior.C * η) := by
    refine iSup₂_le fun q hq => ?_
    have h₀ : 0 ≤ gradientLength X.T.slab (fun p => Real.log (X.T.slab.n p)) q :=
      Real.sqrt_nonneg _
    rw [Real.enorm_of_nonneg h₀]
    refine ENNReal.ofReal_le_ofReal ((s₂ q hq).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by linarith)) zero_le_two
  have hsum : ENNReal.ofReal (a * η) + ENNReal.ofReal (a * η) + ENNReal.ofReal (a * η) +
      ENNReal.ofReal (budgetFactor * η) + ENNReal.ofReal (2 * C.low.exterior.C * η) =
        ENNReal.ofReal ((3 * a + budgetFactor + 2 * C.low.exterior.C) * η) := by
    have p₁ : 0 ≤ a * η := mul_nonneg ha₀ hη
    have p₂ : 0 ≤ budgetFactor * η := mul_nonneg (by linarith) hη
    have p₃ : 0 ≤ 2 * C.low.exterior.C * η := mul_nonneg (by linarith) hη
    rw [← ENNReal.ofReal_add p₁ p₁,← ENNReal.ofReal_add (by linarith) p₁,
      ← ENNReal.ofReal_add (by linarith) p₂,← ENNReal.ofReal_add (by linarith) p₃]
    exact congrArg ENNReal.ofReal (by ring)
  have g₁ (i : Fin 9) (q : ℝ≥0∞) (hq : 2 ≤ q) (hq' : q ≤ 6) :
      ownNorm X.T univ q (fun p θ => coefficientLength X.phase θ i p) ≤ ENNReal.ofReal (a * η) :=
    (f₁ i q hq hq').trans e₁
  have g₂ := f₂.trans e₁
  have g₃ := f₃.trans e₁
  refine ⟨fun i q hq hq' => (g₁ i q hq hq').trans ?_,?_,?_⟩
  · rw [← hsum]
    exact ((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add
  · rw [← hsum]
    refine add_le_add (add_le_add (add_le_add (g₂.trans le_self_add) g₃) e₂) e₃
  · rw [← hsum]
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (g₁ 0 6 (by norm_num) le_rfl) g₂) (le_self_add.trans g₃)) e₂) e₃

end Curvature.Aggregation.PrefixData
