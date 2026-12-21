import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Background for finite orders on a given development

Remark 1.21, `st:fe001-1:background`. All integrals and half powers
are taken in the extended nonnegative reals. Only the finiteness
conclusion for the half power requires a finite input.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Curvature.Introduction.FiniteOrders

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem borel_preimage [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X]
    [BorelSpace Y] {f : X → Y} (hf : Continuous f) :
    Measurable f ∧ ∀ E : Set Y, MeasurableSet E → MeasurableSet (f ⁻¹' E) :=
  ⟨hf.measurable, fun _ he => he.preimage hf.measurable⟩

theorem integral_order (μ : Measure X) {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, g x ∂μ := lintegral_mono h

theorem constants (μ : Measure X) (c : ℝ≥0∞) (E : Set X) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ _ in E, c ∂μ) = c * μ E ∧
    (∫⁻ x, c * f x ∂μ) = c * ∫⁻ x, f x ∂μ :=
  ⟨setLIntegral_const E c,lintegral_const_mul c hf⟩

theorem finite_sum (μ : Measure X) (s : Finset ι) {f : ι → X → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ :=
  lintegral_finsetSum s hf

theorem half_power :
    Monotone (fun x : ℝ≥0∞ => x ^ (1/2:ℝ)) ∧ ∀ x : ℝ≥0∞, x < ⊤ → x ^ (1/2:ℝ) < ⊤ :=
  ⟨fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num),
    fun _ hx => ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne⟩

theorem floor (a : ℝ) (l : ℤ) : ⌊a⌋ = l ↔ (l : ℝ) ≤ a ∧ a < l + 1 :=
  Int.floor_eq_iff

end Curvature.Introduction.FiniteOrders
