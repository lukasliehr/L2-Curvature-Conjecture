import Curvature.Fourier.ProductL2
import Curvature.Measure.ChartDensity.Volume
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measurable sections and integration for atoms

Part 18, Lemmas 122.9 (`st:xb-185:borel-hull`) and 122.10
(`st:fm185-1:sections`), and Remark 122.8 (`st:a20-cartan-masks:background`).
Use the product σ-algebra with the chosen measure on the slice, either
Borel or completed. The zero convention for sections is pointwise.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal symmDiff Manifold

namespace Curvature.MaskBackground

variable {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    {ν : Measure S} {μ : Measure Y}

/-- Lemma 122.9, with a representative containing the original set. -/
theorem borel_hull {A : Set Y} (hA : MeasurableSet (α := NullMeasurableSpace Y μ) A) :
    ∃ B N : Set Y, MeasurableSet B ∧ MeasurableSet N ∧ A ⊆ B ∧ A ∆ B ⊆ N ∧ μ N = 0 := by
  obtain ⟨B, hAB, hB, he⟩ :=
    (show NullMeasurableSet A μ from hA).exists_measurable_superset_ae_eq
  obtain ⟨N, hN, hm, hz⟩ :=
    exists_measurable_superset_of_null (measure_symmDiff_eq_zero_iff.mpr he.symm)
  exact ⟨B, N, hB, hm, hAB, hN, hz⟩

section Representatives
open Fourier.ProductL2

variable (ν : Measure S) (μ : Measure Y) (E : Type*) [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]

/-- Joint representatives and the converse measurable map into the same
class space. No integrability in the parameter is required. -/
structure Sections : Prop where
  separable : SeparableSpace (Lp ℝ 2 μ)
  joint : ∀ F : S → Lp E 2 μ, AEStronglyMeasurable F ν →
    ∃ f : S × Y → E, Measurable f ∧ ∀ᵐ s ∂ν,
      MemLp (fun y => f (s,y)) 2 μ ∧ slice μ f s = F s
  sections : ∀ f : S × Y → E, Measurable f → StronglyMeasurable (slice μ f)
  finite : ∀ f : S × Y → E, Measurable f → ∀ s,
    (∫⁻ y, ‖f (s,y)‖ₑ ^ 2 ∂μ) < ∞ → ⇑(slice μ f s) =ᵐ[μ] fun y => f (s,y)
  infinite : ∀ f : S × Y → E, ∀ s,
    (∫⁻ y, ‖f (s,y)‖ₑ ^ 2 ∂μ) = ∞ → slice μ f s = 0

theorem sections_of_separable [SFinite μ] [SeparableSpace (Lp ℝ 2 μ)]
    [SeparableSpace E] [CompleteSpace E] : Sections ν μ E := by
  refine ⟨inferInstance, fun _ hf => joint_measurable hf,
    fun _ hf => measurable_slice hf, ?_, ?_⟩
  · intro f hf s hs
    apply coe_slice
    refine ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
    rw [← slice_square μ (fun y => f (s,y))] at hs
    exact lt_top_iff_ne_top.mpr fun h => by simp [h] at hs
  · intro f s hs
    apply slice_zero
    intro hm
    rw [← slice_square μ (fun y => f (s,y))] at hs
    exact (ENNReal.pow_lt_top hm.2).ne hs

variable [TopologicalSpace Y] [SecondCountableTopology Y] [BorelSpace Y]

/-- Lemma 122.10. On passing to the completion, separability is that of
the measure. Countable generation is used only on the Borel space. -/
theorem sections [SigmaFinite μ] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Sections ν μ E ∧ Sections ν μ.completion E := by
  letI := FiniteDimensional.proper_real E
  letI := (measurePreserving_from_completion μ).sigmaFinite
  obtain ⟨hs, hc⟩ := Fourier.separable_square_classes μ ℝ
  exact ⟨sections_of_separable ν μ E, sections_of_separable ν μ.completion E⟩

/-- Borel restrictions of smooth volume, including subsets meeting a
boundary. Complex Hilbert targets use their underlying real structure. -/
theorem volume_sections [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    [ChartedSpace H Y] [IsManifold I 1 Y] {g : BilinearField I Y}
    (hg : SmoothMetric I g) (A : Set Y) :
    let ρ := (hg.volumeMeasure b).restrict A
    Sections ν ρ E ∧ Sections ν ρ.completion E := by
  letI := (hg.volumeMeasure_properties b).2.2
  exact sections ν _ E

end Representatives

/-- Item (1), with s-finiteness needed only for the inner measure. -/
theorem tonelli [SFinite μ] {h : S × Y → ℝ≥0∞} (hh : Measurable h) :
    Measurable (fun s => ∫⁻ y, h (s,y) ∂μ) ∧
    (∫⁻ s, ∫⁻ y, h (s,y) ∂μ ∂ν) = ∫⁻ z, h z ∂ν.prod μ :=
  ⟨hh.lintegral_prod_right', (lintegral_prod _ hh.aemeasurable).symm⟩

/-- Item (2), using a complete real target for ordinary integration. -/
theorem bochner [SFinite ν] [SFinite μ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {h : S × Y → E} (hh : Integrable h (ν.prod μ)) :
    (∀ᵐ s ∂ν, Integrable (fun y => h (s,y)) μ) ∧
    Integrable (fun s => ∫ y, h (s,y) ∂μ) ν ∧
    (∫ s, ∫ y, h (s,y) ∂μ ∂ν) = ∫ z, h z ∂ν.prod μ :=
  ⟨hh.prod_right_ae, hh.integral_prod_left, (integral_prod _ hh).symm⟩

theorem linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) {h : S → E} (hh : Integrable h ν) :
    Integrable (fun s => T (h s)) ν ∧ (∫ s, T (h s) ∂ν) = T (∫ s, h s ∂ν) :=
  ⟨T.integrable_comp hh, T.integral_comp_comm hh⟩

theorem real_part {h : S → ℂ} (hh : Integrable h ν) :
    Integrable (fun s => (h s).re) ν ∧ (∫ s, (h s).re ∂ν) = (∫ s, h s ∂ν).re :=
  linear Complex.reCLM hh

/-- Item (3) for the complex atom space and item (4) for the two scalar targets. -/
theorem atoms [TopologicalSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (ν : Measure S) (μ : Measure Y) [SigmaFinite μ] :
    Sections ν μ ℂ ∧ Sections ν μ.completion ℂ :=
  sections ν μ ℂ

theorem complete (μ : Measure Y) :
    CompleteSpace (Lp ℝ 2 μ) ∧ CompleteSpace (Lp ℂ 2 μ) :=
  ⟨inferInstance, inferInstance⟩

theorem compact_bound {Z : Type*} [TopologicalSpace Z] {K : Set Z} (hK : IsCompact K)
    {h : Z → ℝ} (hh : ContinuousOn h K) : ∃ C, ∀ x ∈ K, |h x| ≤ C := by
  simpa only [Real.norm_eq_abs] using hK.exists_bound_of_continuousOn hh

end Curvature.MaskBackground
