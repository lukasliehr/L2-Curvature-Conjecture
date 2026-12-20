import Curvature.Weighted.Spaces
import Curvature.Measure.Dilation
import Curvature.Measure.GeometryBackground

/-!
# Dilation and completed representatives in dimension three

Parts B1, B10 and B11 of Remark 5.1, `st:weighted:background`. A
restricted measure is completed after restriction for representatives.
The global completion is used for dilation on completed measurable sets.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal Topology Distributions

noncomputable section

namespace Curvature.Weighted

variable {t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dilation of Borel sets and arbitrary null sets in both directions. -/
theorem dilation_borel (ht : 0 < t) (A : Set X) :
    (MeasurableSet ((fun x => t • x) '' A) ↔ MeasurableSet A) ∧
    (MeasurableSet ((fun x => t • x) ⁻¹' A) ↔ MeasurableSet A) ∧
    (volume A = 0 → volume ((fun x => t • x) '' A) = 0 ∧
      volume ((fun x => t • x) ⁻¹' A) = 0) := by
  let e := dilationEquiv (0 : X) ht
  have he : ⇑e = fun x => t • x := funext fun y => zero_add (t • y : X)
  rw [← he]
  exact ⟨e.measurableSet_image, e.measurableSet_preimage, scaled_null
    (dilation_preserving volume (0 : X) ht) (by positivity)⟩

abbrev CompletedX := NullMeasurableSpace X (volume : Measure X)

theorem dilation_completed (ht : 0 < t) (A : Set CompletedX) :
    let T := dilationEquivCompletion volume (0 : X) ht
    (MeasurableSet (T '' A) ↔ MeasurableSet A) ∧
    (MeasurableSet (T ⁻¹' A) ↔ MeasurableSet A) ∧
    (volume.completion A = 0 → volume.completion (T '' A) = 0 ∧
      volume.completion (T ⁻¹' A) = 0) := by
  intro T
  exact ⟨T.measurableSet_image, T.measurableSet_preimage,
    scaled_null (dilation_preserving_completion volume (0 : X) ht) (by positivity)⟩

theorem lintegral_dilate (ht : 0 < t) (A : Set X) (f : X → ℝ≥0∞) :
    (∫⁻ y in A, f (t • y)) = ENNReal.ofReal ((t ^ 3)⁻¹) * ∫⁻ x in (fun y : X => t • y) '' A, f x := by
  simpa [X, Sobolev.Domain] using dilation_lintegral volume (0 : X) ht A f

theorem integral_dilate (ht : 0 < t) (A : Set X) {f : X → E}
    (hf : IntegrableOn f ((fun y : X => t • y) '' A) volume) :
    IntegrableOn (fun y => f (t • y)) A volume ∧
    (∫ y in A, f (t • y)) = (t ^ 3)⁻¹ • ∫ x in (fun y : X => t • y) '' A, f x := by
  simpa [X, Sobolev.Domain] using dilation_integral (μ := volume) (0 : X) ht A
    (f := f) (by simpa using hf)

theorem lintegral_dilate_completed (ht : 0 < t) (A : Set X) (f : X → ℝ≥0∞) :
    (∫⁻ y in A, f (dilationEquivCompletion volume (0 : X) ht y) ∂(volume : Measure X).completion) =
      ENNReal.ofReal ((t ^ 3)⁻¹) * ∫⁻ x in (fun y : X => t • y) '' A, f x ∂(volume : Measure X).completion := by
  have he : (fun y : X => (show CompletedX from (0 : X) + t • y)) =
      (fun y : X => (show CompletedX from t • y)) :=
    funext fun y => zero_add (t • y : X)
  have h := dilation_lintegral_completion volume (0 : X) ht A f
  erw [he] at h
  simpa [X, Sobolev.Domain] using h

theorem integral_dilate_completed (ht : 0 < t) (A : Set X) {f : X → E}
    (hf : IntegrableOn (α := CompletedX) f ((fun y : X => t • y) '' A) volume.completion) :
    IntegrableOn (α := CompletedX) (fun y => f (dilationEquivCompletion volume (0 : X) ht y))
      A volume.completion ∧
    (∫ y in A, f (dilationEquivCompletion volume (0 : X) ht y) ∂(volume : Measure X).completion) =
      (t ^ 3)⁻¹ • ∫ x in (fun y : X => t • y) '' A, f x ∂(volume : Measure X).completion := by
  have he : (fun y : X => (show CompletedX from (0 : X) + t • y)) =
      (fun y : X => (show CompletedX from t • y)) :=
    funext fun y => zero_add (t • y : X)
  have h := dilation_integral_completion (μ := volume) (0 : X) ht A (f := f)
  erw [he] at h
  simpa [X, Sobolev.Domain] using h hf

variable {Ω : Region} {f : X → E}

omit [NormedSpace ℝ E] in
/-- A completed representative can always be replaced by a Borel map. -/
theorem borel_representative [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hf : Measurable (α := NullMeasurableSpace X (vol Ω)) f) :
    ∃ g : X → E, Measurable g ∧ f =ᵐ[vol Ω] g :=
  exists_measurable_representative hf

omit [NormedSpace ℝ E] in
theorem size_completion (hf : AEStronglyMeasurable f (vol Ω)) (p : ℝ≥0∞) :
    eLpNorm (α := NullMeasurableSpace X (vol Ω)) f p (vol Ω).completion =
      eLpNorm f p (vol Ω) :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_from_completion (vol Ω))

/-- The selected Borel field gives the same weighted space element. -/
theorem weighted_representative [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {s : ℕ} {δ : ℝ} (hf : MemWeighted Ω s δ f) :
    ∃ g : X → E, Measurable g ∧ f =ᵐ[vol Ω] g ∧ MemWeighted Ω s δ g ∧
      weightedNorm Ω s δ f = weightedNorm Ω s δ g := by
  have hm := hf.1.localL2.aestronglyMeasurable.aemeasurable
  exact ⟨hm.mk f, hm.measurable_mk, hm.ae_eq_mk, hf.congr hm.ae_eq_mk,
    hf.1.norm_congr hm.ae_eq_mk⟩

theorem test_completion (Ω : Region) (f : X → E) (φ : 𝓓(Ω, ℝ)) :
    (∫ x, φ x • f x ∂(vol Ω).completion) = ∫ x, φ x • f x ∂vol Ω :=
  integral_completion_eq

omit [NormedSpace ℝ E] in
theorem l2_norm (u : Lp E 2 (vol Ω)) :
    eLpNorm u 2 (vol Ω) < ⊤ ∧ ‖u‖ = (eLpNorm u 2 (vol Ω)).toReal ∧
    eLpNorm u 2 (vol Ω) = (∫⁻ x, ‖u x‖ₑ ^ 2 ∂vol Ω) ^ (1 / 2 : ℝ) := by
  refine ⟨(Lp.memLp u).2, Lp.norm_def u, ?_⟩
  rw [← eLpNorm_two_sq, ← ENNReal.rpow_two, one_div, ENNReal.rpow_rpow_inv two_ne_zero]

omit [NormedSpace ℝ E] in
theorem l2_sum_bound {ι : Type*} (s : Finset ι) (u : ι → Lp E 2 (vol Ω)) :
    ‖∑ i ∈ s, u i‖ ≤ ∑ i ∈ s, ‖u i‖ := norm_sum_le _ _

end Curvature.Weighted
