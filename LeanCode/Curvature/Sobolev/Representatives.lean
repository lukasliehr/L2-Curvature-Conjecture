import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Extended nonnegative functions on a completed measure space

The domain has an arbitrary measurable space. Both the original and the
completed measures are displayed to keep track of the two σ-algebras.
-/

open MeasureTheory
open scoped ENNReal

namespace Curvature.Sobolev

variable {X : Type*} [m : MeasurableSpace X] {μ : Measure X}

/-- `st:xb-004:extended-representatives`, `part01.tex:4121–4145`.
The Borel σ-algebra of the extended nonnegative reals is countably generated.
The null sets agree on completion, including for a non-σ-finite measure. -/
theorem extendedRepresentative (h : NullMeasurableSpace X μ → ℝ≥0∞)
    (hh : Measurable h) :
    ∃ g : X → ℝ≥0∞, Measurable g ∧ h =ᵐ[μ.completion] g := by
  have hn : NullMeasurable (show X → ℝ≥0∞ from h) μ := hh
  have ha := hn.aemeasurable
  exact ⟨_, ha.measurable_mk, ha.ae_eq_mk⟩

/-- Trimming the completion to the original σ-algebra recovers the original measure. -/
theorem trimCompletion (μ : Measure X) :
    Measure.trim (α := X) μ.completion (show m ≤ _ from fun _ hs ↦ hs.nullMeasurableSet) = μ := by
  exact Measure.ext fun _ hs ↦ trim_measurableSet_eq _ hs

/-- Comparison for the integrals that use these representatives. No finiteness
assumption is needed on the measure or on the value of the integral. -/
theorem lintegral_completion (h : NullMeasurableSpace X μ → ℝ≥0∞)
    (hh : Measurable h) :
    ∫⁻ x, h x ∂μ.completion = ∫⁻ x, h x ∂μ := by
  obtain ⟨g, hg, hge⟩ := extendedRepresentative h hh
  have he : (show X → ℝ≥0∞ from h) =ᵐ[μ] g := hge
  rw [lintegral_congr_ae hge, lintegral_congr_ae he]
  exact ((congrArg (fun ν : Measure X ↦ ∫⁻ x, g x ∂ν) (trimCompletion μ)).symm.trans
    (lintegral_trim (μ := μ.completion) _ hg)).symm

end Curvature.Sobolev
