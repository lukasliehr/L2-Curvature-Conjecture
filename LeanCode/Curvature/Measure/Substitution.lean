import Curvature.Measure.Representative
import Curvature.Sobolev.Representatives
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Jacobian substitution for completed measures

Part 2, Lemma 10.9 (`st:fm010-1:completed-substitution`). Both domain measures
are restrictions of the same ambient Borel volume. The integral formula
is stated for their completions. No assumption is made on the values of
the two chart representatives outside their open sets.
-/

open Filter MeasureTheory Set

open scoped ENNReal

namespace Curvature

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Φ : OpenPartialHomeomorph E E}

/-- Null preimages, including arbitrary subsets of null sets. The
differentiability used here is that of the inverse. -/
theorem chart_preimage_null (hi : ContDiffOn ℝ 1 Φ.symm Φ.target)
    {N : Set E} (hN : μ.restrict Φ.target N = 0) :
    μ.restrict Φ.source (Φ ⁻¹' N) = 0 := by
  rw [Measure.restrict_apply' Φ.open_target.measurableSet, inter_comm] at hN
  rw [Measure.restrict_apply' Φ.open_source.measurableSet, inter_comm,
    ← Φ.source_inter_preimage_target_inter, ← Φ.symm_image_target_inter_eq]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    ((hi.differentiableOn one_ne_zero).mono inter_subset_left) hN

/-- Pullback identifies equal representatives almost everywhere. -/
theorem chart_pullback_ae (hi : ContDiffOn ℝ 1 Φ.symm Φ.target)
    {g h : E → Y} (he : g =ᵐ[μ.restrict Φ.target] h) :
    g ∘ Φ =ᵐ[μ.restrict Φ.source] h ∘ Φ :=
  ae_iff.mpr (chart_preimage_null hi (ae_iff.mp he))

/-- The pullback of a completed-measurable function has an originally
measurable representative. Applies in particular to real and extended
nonnegative functions. -/
theorem chart_pullback_measurable [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    (hi : ContDiffOn ℝ 1 Φ.symm Φ.target)
    {g : E → Y} (hg : NullMeasurable g (μ.restrict Φ.target)) :
    AEMeasurable (g ∘ Φ) (μ.restrict Φ.source) := by
  obtain ⟨h, hh, he⟩ := exists_measurable_representative hg
  exact (hh.comp_aemeasurable (Φ.continuousOn.aemeasurable Φ.open_source.measurableSet)).congr
    (chart_pullback_ae hi he.symm)

/-- Completed substitution, including infinite values of the integral.
The weighted integrand and the unweighted pullback are each measurable
for the completed source measure. -/
theorem completed_substitution (hf : ContDiffOn ℝ 1 Φ Φ.source)
    (hi : ContDiffOn ℝ 1 Φ.symm Φ.target)
    {g : E → ℝ≥0∞} (hg : NullMeasurable g (μ.restrict Φ.target)) :
    NullMeasurable (g ∘ Φ) (μ.restrict Φ.source) ∧
    NullMeasurable (fun x ↦ g (Φ x) * ENNReal.ofReal |(fderiv ℝ Φ x).det|)
      (μ.restrict Φ.source) ∧
    (∫⁻ y, g y ∂(μ.restrict Φ.target).completion) =
      ∫⁻ x, g (Φ x) * ENNReal.ofReal |(fderiv ℝ Φ x).det| ∂(μ.restrict Φ.source).completion := by
  have hd (x) (hx : x ∈ Φ.source) : HasFDerivWithinAt Φ (fderiv ℝ Φ x) Φ.source x :=
    ((hf.contDiffAt (Φ.open_source.mem_nhds hx)).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hp := chart_pullback_measurable hi hg
  have hJ := aemeasurable_ofReal_abs_det_fderivWithin μ Φ.open_source.measurableSet hd
  have hw : NullMeasurable (fun x ↦ g (Φ x) * ENNReal.ofReal |(fderiv ℝ Φ x).det|)
      (μ.restrict Φ.source) := (hp.mul hJ).nullMeasurable
  refine ⟨hp.nullMeasurable, hw, ?_⟩
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    Φ.open_source.measurableSet hd Φ.injOn g
  rw [Φ.image_source_eq_target] at h
  refine (Sobolev.lintegral_completion _ hg.measurable').trans
    (h.trans (Eq.trans ?_ (Sobolev.lintegral_completion _ hw.measurable').symm))
  exact lintegral_congr fun _ ↦ mul_comm _ _

end Curvature
