import Curvature.Measure.GeometryBackground

/-!
# Substitution under a C¹ diffeomorphism

Part 2, Lemma 7.4 (`st:xb-007:substitution`). The source and target
have their own restricted and completed measures, even when one is
empty. Values of either representative outside the open set are free.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Curvature

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Φ : OpenPartialHomeomorph E E}

/-- Null pullback, nonnegative substitution and Bochner substitution. -/
theorem diffeomorphism_substitution (hf : ContDiffOn ℝ 1 Φ Φ.source)
    (hi : ContDiffOn ℝ 1 Φ.symm Φ.target) :
    (∀ N : Set E, (μ.restrict Φ.target).completion N = 0 →
      (μ.restrict Φ.source).completion (Φ ⁻¹' N) = 0) ∧
    (∀ f : E → ℝ≥0∞, Measurable (α := NullMeasurableSpace E (μ.restrict Φ.target)) f →
      (∫⁻ x, ENNReal.ofReal |(fderiv ℝ Φ x).det| * f (Φ x) ∂(μ.restrict Φ.source).completion) =
        ∫⁻ y, f y ∂(μ.restrict Φ.target).completion) ∧
    (∀ f : E → F, Integrable (α := NullMeasurableSpace E (μ.restrict Φ.target))
      f (μ.restrict Φ.target).completion →
      Integrable (α := NullMeasurableSpace E (μ.restrict Φ.source))
        (fun x ↦ |(fderiv ℝ Φ x).det| • f (Φ x)) (μ.restrict Φ.source).completion ∧
      (∫ x, |(fderiv ℝ Φ x).det| • f (Φ x) ∂(μ.restrict Φ.source).completion) =
        ∫ y, f y ∂(μ.restrict Φ.target).completion) := by
  refine ⟨fun N hN ↦ chart_preimage_null (μ := μ) hi hN, fun f hm ↦ ?_, fun f h ↦ ?_⟩
  · rw [(completed_substitution (μ := μ) hf hi (g := f) hm).2.2]
    exact lintegral_congr fun _ ↦ mul_comm _ _
  · have he := completed_bochner_substitution (ν := μ) hf f
    exact ⟨he.1.mp h, he.2.symm⟩

end Curvature
