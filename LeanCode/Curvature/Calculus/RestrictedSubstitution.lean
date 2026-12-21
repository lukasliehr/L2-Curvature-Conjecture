import Curvature.Measure.Diffeomorphism
import Curvature.Measure.Dilation

/-!
# Jacobian substitution on completed measurable chart subsets

Part 3, `st:xb-016:restricted-substitution`. Choose a Borel subset
equal almost everywhere to the given set. Its image differs from
the desired image only by a null set. All completed integrals below
restrict the completed ambient volume itself.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Curvature.RestrictedSubstitution

section Completion

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
private theorem integrable_iff (hs : NullMeasurableSet s μ) (f : X → F) :
    IntegrableOn (α := NullMeasurableSpace X μ) f s μ.completion ↔ IntegrableOn f s μ := by
  obtain ⟨t,_,ht,he⟩ := hs.exists_measurable_subset_ae_eq
  have he' : t =ᵐ[μ.completion] s := he
  rw [IntegrableOn,IntegrableOn,← Measure.restrict_congr_set he',← Measure.restrict_congr_set he]
  exact ((integrable_indicator_iff (μ := μ.completion) (f := f)
    (show MeasurableSet (α := NullMeasurableSpace X μ) t from ht.nullMeasurableSet)).symm.trans
      (integrable_completion_iff (μ := μ) (f := t.indicator f))).trans (integrable_indicator_iff ht)

private theorem integral_eq (hs : NullMeasurableSet s μ) (f : X → F) :
    (∫ x in s, f x ∂μ.completion) = ∫ x in s, f x ∂μ := by
  have hc : MeasurableSet (α := NullMeasurableSpace X μ) s := hs
  exact (integral_indicator (μ := μ.completion) (f := f) hc).symm.trans
    ((integral_completion_eq (μ := μ) (f := s.indicator f)).trans (integral_indicator₀ hs))

private theorem lintegral_eq (hs : NullMeasurableSet s μ) (f : X → ℝ≥0∞)
    (hf : AEMeasurable f (μ.restrict s)) :
    (∫⁻ x in s, f x ∂μ.completion) = ∫⁻ x in s, f x ∂μ := by
  have hc : MeasurableSet (α := NullMeasurableSpace X μ) s := hs
  have ha := ((aemeasurable_indicator_iff₀ hs).mpr hf).nullMeasurable
  exact (lintegral_indicator (μ := μ.completion) hc f).symm.trans
    ((Sobolev.lintegral_completion _ ha.measurable').trans (lintegral_indicator₀ hs f))

end Completion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Φ : OpenPartialHomeomorph E E} {s : Set E}

theorem image (hf : ContDiffOn ℝ 1 Φ Φ.source) (hs : s ⊆ Φ.source)
    (hm : NullMeasurableSet s μ) : NullMeasurableSet (Φ '' s) μ :=
  nullMeasurable_image_of_fderivWithin μ hm (Wave.patch_derivative Φ.open_source hf hs)
    (Φ.injOn.mono hs)

theorem image_null (hf : ContDiffOn ℝ 1 Φ Φ.source) (hs : s ⊆ Φ.source)
    (hm : μ s = 0) : μ (Φ '' s) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    ((hf.differentiableOn one_ne_zero).mono hs) hm

/-- Substitution before completing the measure, but with arbitrary
Lebesgue-measurable domains and arbitrary representatives. -/
theorem borel (hf : ContDiffOn ℝ 1 Φ Φ.source) (hs : s ⊆ Φ.source)
    (hm : NullMeasurableSet s μ) (h : E → ℝ≥0∞) (f : E → F) :
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ Φ x).det| * h (Φ x) ∂μ) =
      (∫⁻ y in Φ '' s, h y ∂μ) ∧
    (IntegrableOn f (Φ '' s) μ ↔ IntegrableOn (fun x => |(fderiv ℝ Φ x).det| • f (Φ x)) s μ) ∧
    (∫ x in s, |(fderiv ℝ Φ x).det| • f (Φ x) ∂μ) = ∫ y in Φ '' s, f y ∂μ := by
  obtain ⟨t,ht,htm,he⟩ := hm.exists_measurable_subset_ae_eq
  have he' : Φ '' t =ᵐ[μ] Φ '' s := by
    have hu : s = t ∪ (s \ t) := by simp [union_eq_self_of_subset_left ht]
    rw [hu,image_union]
    exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr
      (image_null hf (sdiff_subset.trans hs) (ae_eq_set.mp he).2))).symm
  obtain ⟨_,h₁,h₂,h₃⟩ := Wave.jacobian_substitution μ htm (Φ.injOn.mono (ht.trans hs))
    (Wave.patch_derivative Φ.open_source hf (ht.trans hs)) h f
  unfold IntegrableOn
  rw [← Measure.restrict_congr_set he,← Measure.restrict_congr_set he']
  exact ⟨h₁.symm,h₂,h₃.symm⟩

theorem nonnegative (hf : ContDiffOn ℝ 1 Φ Φ.source) (hi : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hs : s ⊆ Φ.source) (hm : NullMeasurableSet s μ) {h : E → ℝ≥0∞}
    (hh : AEMeasurable (α := NullMeasurableSpace E μ) h (μ.completion.restrict (Φ '' s))) :
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ Φ x).det| * h (Φ x) ∂μ.completion) =
      ∫⁻ y in Φ '' s, h y ∂μ.completion := by
  have ht := image hf hs hm
  let g := (Φ '' s).indicator h
  have hg : NullMeasurable g μ := ((aemeasurable_indicator_iff
    (show MeasurableSet (α := NullMeasurableSpace E μ) (Φ '' s) from ht)).mpr
      hh).nullMeasurable.measurable_of_complete
  have hc := (chart_pullback_measurable hi
    (hg.aemeasurable.restrict (s := Φ.target)).nullMeasurable).mono_measure
      (Measure.restrict_mono_set μ hs)
  have he : AEMeasurable (fun x => h (Φ x)) (μ.restrict s) := by
    apply hc.congr
    filter_upwards [ae_restrict_mem₀ hm] with x hx using indicator_of_mem (mem_image_of_mem Φ hx) h
  have hj := (aemeasurable_ofReal_abs_det_fderivWithin μ Φ.open_source.measurableSet
    (Wave.patch_derivative Φ.open_source hf Subset.rfl)).mono_measure (Measure.restrict_mono_set μ hs)
  exact (lintegral_eq hm _ (hj.mul he)).trans (((borel hf hs hm h (0 : E → ℝ)).1).trans
    (lintegral_eq ht _ ((aemeasurable_indicator_iff₀ ht).mp hg.aemeasurable)).symm)

theorem bochner (hf : ContDiffOn ℝ 1 Φ Φ.source) (hs : s ⊆ Φ.source)
    (hm : NullMeasurableSet s μ) {f : E → F}
    (hh : IntegrableOn (α := NullMeasurableSpace E μ) f (Φ '' s) μ.completion) :
    IntegrableOn (α := NullMeasurableSpace E μ) (fun x => |(fderiv ℝ Φ x).det| • f (Φ x)) s
      μ.completion ∧
    (∫ x in s, |(fderiv ℝ Φ x).det| • f (Φ x) ∂μ.completion) =
      ∫ y in Φ '' s, f y ∂μ.completion := by
  have ht := image hf hs hm
  obtain ⟨h₁,h₂⟩ := (borel hf hs hm 0 f).2
  exact ⟨(integrable_iff hm _).mpr (h₁.mp ((integrable_iff ht _).mp hh)),
    (integral_eq hm _).trans (h₂.trans (integral_eq ht _).symm)⟩

theorem images (hf : ContDiffOn ℝ 1 Φ Φ.source) (hi : ContDiffOn ℝ 1 Φ.symm Φ.target) :
    (∀ s ⊆ Φ.source, NullMeasurableSet s μ → NullMeasurableSet (Φ '' s) μ) ∧
    (∀ s ⊆ Φ.source, μ s = 0 → μ (Φ '' s) = 0) ∧
    (∀ s ⊆ Φ.target, NullMeasurableSet s μ → NullMeasurableSet (Φ.symm '' s) μ) ∧
    (∀ s ⊆ Φ.target, μ s = 0 → μ (Φ.symm '' s) = 0) :=
  ⟨fun _ => image hf,fun _ => image_null hf,fun _ => image hi,fun _ => image_null hi⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem translated (a : E) :
    (fun x : E => a + (1 : ℝ) • x) = fun x => x + a :=
  funext fun x => by rw [one_smul,add_comm]

/-- Translation version used in item (B5) of the weighted background. -/
theorem translate_nonnegative (μ : Measure E) [μ.IsAddHaarMeasure] (s : Set E)
    (a : E) (h : E → ℝ≥0∞) :
    (∫⁻ x in s, h ((fun x : E => x + a) x) ∂μ.completion) =
      ∫⁻ y in (fun x : E => x + a) '' s, h y ∂μ.completion := by
  have H := dilation_lintegral_completion μ a one_pos s h
  have he (x : NullMeasurableSpace E μ) :
      dilationEquivCompletion μ a one_pos x = (fun x : E => x + a) x :=
    congrFun (translated a) x
  erw [translated a] at H
  simp only [he,one_pow,inv_one,ENNReal.ofReal_one,one_mul] at H
  exact H

theorem translate_bochner (s : Set E) (a : E) {f : E → F}
    (hh : IntegrableOn (α := NullMeasurableSpace E μ) f ((fun x : E => x + a) '' s) μ.completion) :
    IntegrableOn (α := NullMeasurableSpace E μ) (fun x => f ((fun x : E => x + a) x)) s μ.completion ∧
    (∫ x in s, f ((fun x : E => x + a) x) ∂μ.completion) =
      ∫ y in (fun x : E => x + a) '' s, f y ∂μ.completion := by
  have h := dilation_integral_completion (μ := μ) a one_pos s (f := f)
    (by erw [translated a]; exact hh)
  have he (x : NullMeasurableSpace E μ) :
      dilationEquivCompletion μ a one_pos x = (fun x : E => x + a) x :=
    congrFun (translated a) x
  erw [translated a] at h
  simp only [he,one_pow,inv_one,one_smul] at h
  exact h

end Curvature.RestrictedSubstitution
