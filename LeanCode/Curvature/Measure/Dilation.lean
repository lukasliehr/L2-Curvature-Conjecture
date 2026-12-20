import Mathlib.MeasureTheory.Integral.IntegrableOn
import Curvature.Measure.Affine
import Curvature.Measure.Completion

/-!
# Translated dilations on Borel and completed volume

Part 3, Lemma 12.2 (`st:xb-012:affine-volume`). The Borel and completed
maps are measurable equivalences. The image and pullback identities
below allow arbitrary spatial sets, including sets of infinite volume.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal

noncomputable section

namespace Curvature

section Scale

variable {X G : Type*} [MeasurableSpace X] {m : Measure X}
    {e : X ≃ᵐ X} {c : ℝ}

/-- The restriction is a measure on the ambient space. -/
theorem scaled_restrict (he : MeasurePreserving e m (ENNReal.ofReal c • m)) (s : Set X) :
    (m.restrict s).map e = ENNReal.ofReal c • m.restrict (e '' s) := by
  rw [(he.restrict_image_emb e.measurableEmbedding s).map_eq, Measure.restrict_smul]

theorem scaled_image (he : MeasurePreserving e m (ENNReal.ofReal c • m))
    (hc : 0 < c) (s : Set X) : m (e '' s) = ENNReal.ofReal c⁻¹ * m s := by
  have h := he.measure_preimage_emb e.measurableEmbedding (e '' s)
  rw [preimage_image_eq _ e.injective, Measure.smul_apply, smul_eq_mul] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le,
    inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- Both directions preserve arbitrary null subsets. -/
theorem scaled_null (he : MeasurePreserving e m (ENNReal.ofReal c • m))
    (hc : 0 < c) {s : Set X} (hs : m s = 0) : m (e '' s) = 0 ∧ m (e ⁻¹' s) = 0 := by
  rw [scaled_image he hc, he.measure_preimage_emb e.measurableEmbedding,
    Measure.smul_apply, smul_eq_mul, hs, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- Restricting the completed measure to a Borel patch and forgetting
the completion recovers the original restricted measure. -/
theorem restriction_from_completion {s : Set X} (hs : MeasurableSet s) (m : Measure X) :
    MeasurePreserving (α := NullMeasurableSpace X m) (β := X) id
      (m.completion.restrict s) (m.restrict s) :=
  (measurePreserving_from_completion m).restrict_preimage hs

theorem lintegral_restrict_completion {s : Set X} (hs : MeasurableSet s) (m : Measure X)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in s, f y ∂m.completion) = ∫⁻ y in s, f y ∂m :=
  (restriction_from_completion hs m).lintegral_comp hf

theorem integral_restrict_completion [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set X} (hs : MeasurableSet s) {f : X → G} (hf : IntegrableOn f s m) :
    IntegrableOn (α := NullMeasurableSpace X m) f s m.completion ∧
    (∫ y in s, f y ∂m.completion) = ∫ y in s, f y ∂m := by
  have hi := restriction_from_completion hs m
  refine ⟨hi.integrable_comp_of_integrable hf, ?_⟩
  have he := integral_map hi.aemeasurable (f := f)
    (by rw [hi.map_eq]; exact hf.aestronglyMeasurable)
  rw [hi.map_eq] at he
  exact he.symm

theorem scaled_lintegral (he : MeasurePreserving e m (ENNReal.ofReal c • m)) (s : Set X)
    (f : X → ℝ≥0∞) :
    (∫⁻ y in s, f (e y) ∂m) = ENNReal.ofReal c * ∫⁻ x in e '' s, f x ∂m := by
  rw [← lintegral_map_equiv f e, scaled_restrict he, lintegral_smul_measure]
  rfl

theorem scaled_integral [NormedAddCommGroup G] [NormedSpace ℝ G]
    (he : MeasurePreserving e m (ENNReal.ofReal c • m)) (hc : 0 ≤ c)
    (s : Set X) {f : X → G} (hf : IntegrableOn f (e '' s) m) :
    IntegrableOn (fun y ↦ f (e y)) s m ∧
    (∫ y in s, f (e y) ∂m) = c • ∫ x in e '' s, f x ∂m := by
  have hi : Integrable f ((m.restrict s).map e) := by
    rw [scaled_restrict he]
    exact hf.integrable.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hi.comp_measurable e.measurable, ?_⟩
  rw [← e.measurableEmbedding.integral_map f, scaled_restrict he, integral_smul_measure,
    ENNReal.toReal_ofReal hc]

end Scale

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : E) {r : ℝ}

/-- Translation after dilation, with the explicit inverse. -/
def dilationEquiv (hr : 0 < r) : E ≃ᵐ E where
  toFun y := b + r • y
  invFun x := -(r⁻¹ • b) + r⁻¹ • x
  left_inv y := by simp [smul_add, inv_smul_smul₀ hr.ne']
  right_inv x := by simp [smul_add, smul_inv_smul₀ hr.ne']
  measurable_toFun := (continuous_const.add (continuous_const.smul continuous_id)).measurable
  measurable_invFun := (continuous_const.add (continuous_const.smul continuous_id)).measurable

theorem dilation_preserving (hr : 0 < r) :
    MeasurePreserving (dilationEquiv b hr) μ (ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹) • μ) := by
  refine ⟨(dilationEquiv b hr).measurable, ?_⟩
  change μ.map ((fun z ↦ b + z) ∘ (fun y : E ↦ r • y)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul μ hr.ne',
    abs_of_pos (inv_pos.mpr (pow_pos hr _)), Measure.map_smul, map_add_left_eq_self]

theorem dilation_measurable_completion (hr : 0 < r) :
    Measurable (α := NullMeasurableSpace E μ) (β := NullMeasurableSpace E μ)
      (dilationEquiv b hr) := by
  have he := dilation_preserving μ b hr
  have hq : Measure.QuasiMeasurePreserving (dilationEquiv b hr) μ μ :=
    ⟨he.measurable, by rw [he.map_eq]; exact Measure.smul_absolutelyContinuous⟩
  exact fun s hs ↦ (show NullMeasurableSet (α := E) s μ from hs).preimage hq

/-- The same affine bijection between the completed spaces. -/
def dilationEquivCompletion (hr : 0 < r) :
    NullMeasurableSpace E μ ≃ᵐ NullMeasurableSpace E μ where
  toEquiv := (dilationEquiv b hr).toEquiv
  measurable_toFun := dilation_measurable_completion μ b hr
  measurable_invFun := dilation_measurable_completion μ (-(r⁻¹ • b)) (inv_pos.mpr hr)

theorem dilation_preserving_completion (hr : 0 < r) :
    MeasurePreserving (dilationEquivCompletion μ b hr) μ.completion
      (ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹) • μ.completion) := by
  refine ⟨(dilationEquivCompletion μ b hr).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (dilationEquivCompletion μ b hr).measurable hs]
  exact (dilation_preserving μ b hr).measure_preimage_emb (dilationEquiv b hr).measurableEmbedding s

theorem dilation_image (hr : 0 < r) (s : Set E) :
    μ ((fun y ↦ b + r • y) '' s) = ENNReal.ofReal (r ^ finrank ℝ E) * μ s := by
  simpa only [inv_inv] using!
    scaled_image (dilation_preserving μ b hr) (inv_pos.mpr (pow_pos hr _)) s

theorem dilation_image_completion (hr : 0 < r) (s : Set E) :
    μ.completion ((fun y ↦ b + r • y) '' s) =
      ENNReal.ofReal (r ^ finrank ℝ E) * μ.completion s := dilation_image μ b hr s

theorem dilation_map_restrict (hr : 0 < r) (s : Set E) :
    (μ.restrict s).map (fun y ↦ b + r • y) =
      ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹) • μ.restrict ((fun y ↦ b + r • y) '' s) :=
  scaled_restrict (dilation_preserving μ b hr) s

theorem dilation_map_restrict_completion (hr : 0 < r) (s : Set E) :
    (μ.completion.restrict s).map (dilationEquivCompletion μ b hr) =
      ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹) • μ.completion.restrict ((fun y ↦ b + r • y) '' s) :=
  scaled_restrict (dilation_preserving_completion μ b hr) s

theorem dilation_lintegral (hr : 0 < r) (s : Set E) (f : E → ℝ≥0∞) :
    (∫⁻ y in s, f (b + r • y) ∂μ) =
      ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹) * ∫⁻ x in (fun y ↦ b + r • y) '' s, f x ∂μ :=
  scaled_lintegral (dilation_preserving μ b hr) s f

theorem dilation_lintegral_completion (hr : 0 < r) (s : Set E) (f : E → ℝ≥0∞) :
    (∫⁻ y in s, f (dilationEquivCompletion μ b hr y) ∂μ.completion) =
      ENNReal.ofReal ((r ^ finrank ℝ E)⁻¹) * ∫⁻ x in (fun y ↦ b + r • y) '' s, f x ∂μ.completion :=
  scaled_lintegral (dilation_preserving_completion μ b hr) s f

variable {μ} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem dilation_integral (hr : 0 < r) (s : Set E) {f : E → G}
    (hf : IntegrableOn f ((fun y ↦ b + r • y) '' s) μ) :
    IntegrableOn (fun y ↦ f (b + r • y)) s μ ∧
    (∫ y in s, f (b + r • y) ∂μ) =
      (r ^ finrank ℝ E)⁻¹ • ∫ x in (fun y ↦ b + r • y) '' s, f x ∂μ :=
  scaled_integral (dilation_preserving μ b hr) (inv_pos.mpr (pow_pos hr _)).le s hf

theorem dilation_integral_completion (hr : 0 < r) (s : Set E) {f : E → G}
    (hf : IntegrableOn (α := NullMeasurableSpace E μ) f ((fun y ↦ b + r • y) '' s) μ.completion) :
    IntegrableOn (α := NullMeasurableSpace E μ) (fun y ↦ f (dilationEquivCompletion μ b hr y)) s μ.completion ∧
    (∫ y in s, f (dilationEquivCompletion μ b hr y) ∂μ.completion) =
      (r ^ finrank ℝ E)⁻¹ • ∫ x in (fun y ↦ b + r • y) '' s, f x ∂μ.completion :=
  scaled_integral (dilation_preserving_completion μ b hr) (inv_pos.mpr (pow_pos hr _)).le s hf

end Curvature
