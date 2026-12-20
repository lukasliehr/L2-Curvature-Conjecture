import Curvature.Measure.Representative
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Strongly measurable representatives and completion

Part 1, Lemma 4.14 (`st:fm004-1:product-volume`), representative and integral
claims. For a separable Banach target, `exists_measurable_representative`
already applies. For an arbitrary Banach target the a.e. separable range
comes from strong measurability on the completion.
-/

open MeasureTheory TopologicalSpace

namespace Curvature

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Forgetting the extra measurable sets pushes the completed measure
forward to the original measure. -/
theorem measurePreserving_from_completion (μ : Measure X) :
    MeasurePreserving (α := NullMeasurableSpace X μ) (β := X) id μ.completion μ := by
  have hm : Measurable (α := NullMeasurableSpace X μ) (β := X) id :=
    fun _ hs ↦ hs.nullMeasurableSet (μ := μ)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  exact μ.completion_apply s

/-- A measure-preserving map remains measure-preserving on both completions. -/
theorem measurePreserving_completion {f : X → Y} (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (α := NullMeasurableSpace X μ) (β := NullMeasurableSpace Y ν) f
      μ.completion ν.completion := by
  have hm : Measurable (α := NullMeasurableSpace X μ) (β := NullMeasurableSpace Y ν) f :=
    fun s hs ↦ (show NullMeasurableSet (α := Y) s ν from hs).preimage hf.quasiMeasurePreserving
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  exact hf.measure_preimage (show NullMeasurableSet (α := Y) s ν from hs)

variable [NormedAddCommGroup E] {f : X → E}

/-- A.e. strong measurability descends to the original σ-algebra. Its
definition supplies a strongly measurable representative agreeing a.e. -/
theorem aestronglyMeasurable_of_completion
    (hf : AEStronglyMeasurable (α := NullMeasurableSpace X μ) f μ.completion) :
    AEStronglyMeasurable f μ := by
  borelize E
  exact aestronglyMeasurable_iff_nullMeasurable_separable.mpr
    ⟨hf.aemeasurable.nullMeasurable.measurable_of_complete, hf.isSeparable_ae_range⟩

/-- The selected representative is integrable with the original measure
and has the completed Bochner integral, with no global separability assumption. -/
theorem exists_integrable_representative_of_completion [NormedSpace ℝ E] [CompleteSpace E]
    (hf : Integrable (α := NullMeasurableSpace X μ) f μ.completion) :
    ∃ g : X → E, StronglyMeasurable g ∧ f =ᵐ[μ] g ∧ Integrable g μ ∧
      (∫ x, g x ∂μ) = ∫ x, f x ∂μ.completion := by
  have hm := aestronglyMeasurable_of_completion (μ := μ) hf.aestronglyMeasurable
  let g := hm.mk f
  have hg : StronglyMeasurable g := hm.stronglyMeasurable_mk
  have hid := measurePreserving_from_completion μ
  refine ⟨g, hg, hm.ae_eq_mk, ?_, ?_⟩
  · exact (hid.integrable_comp hg.aestronglyMeasurable).mp (hf.congr hm.ae_eq_mk)
  · calc
      _ = ∫ x, g x ∂μ.completion := by
        have h := integral_map hid.aemeasurable (f := g) hg.aestronglyMeasurable
        rw [hid.map_eq] at h
        exact h
      _ = _ := integral_congr_ae hm.ae_eq_mk.symm

end Curvature
