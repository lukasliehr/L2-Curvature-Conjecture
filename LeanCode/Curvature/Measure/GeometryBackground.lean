import Curvature.Measure.CompactIntegrals
import Curvature.Measure.ProductVolume
import Curvature.Measure.Substitution
import Curvature.Sobolev.CompletedTests
import Curvature.Wave.Background.Integration

/-!
# Integration in the geometry background

Part 2, Remark 10.1 (`st:geometry:background`), items
`st:geometry:bg-integral`, `st:geometry:bg-limits` and
`st:weighted-end-change:bg-change-of-variables`.

The compact support identities are `compact_coordinate_integral` and
`compact_time_integral`. The arbitrary within-set substitution is
`Wave.jacobian_substitution` and the nonnegative completed formula is
`completed_substitution`. For real targets, `Wave.product_integrals` and
`Wave.dominated_integral_seq` give Fubini and dominated convergence.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Curvature

section Integration

variable {X G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup G] {f : X → G}

/-- Completion preserves integrability in both directions. No separability
or completeness assumption on the normed additive group is required. -/
theorem integrable_completion_iff :
    Integrable (α := NullMeasurableSpace X μ) f μ.completion ↔ Integrable f μ := by
  have hid := measurePreserving_from_completion μ
  exact ⟨fun h ↦ (hid.integrable_comp
    (aestronglyMeasurable_of_completion (μ := μ) h.aestronglyMeasurable)).mp h,
    fun h ↦ hid.integrable_comp_of_integrable h⟩

theorem integral_completion_eq [NormedSpace ℝ G] :
    (∫ x, f x ∂μ.completion) = ∫ x, f x ∂μ := by
  by_cases h : Integrable f μ
  · exact (Sobolev.integral_eq_completion h).symm
  · rw [integral_undef (mt integrable_completion_iff.mp h), integral_undef h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {Φ : OpenPartialHomeomorph E E}

/-- Completed Bochner change of variables, in particular for real and
complex integrands. It applies to any representative and includes both
directions of the integrability assertion. -/
theorem completed_bochner_substitution [NormedSpace ℝ G]
    (hf : ContDiffOn ℝ 1 Φ Φ.source) (g : E → G) :
    (Integrable (α := NullMeasurableSpace E (ν.restrict Φ.target)) g
        (ν.restrict Φ.target).completion ↔
      Integrable (α := NullMeasurableSpace E (ν.restrict Φ.source))
        (fun x ↦ |(fderiv ℝ Φ x).det| • g (Φ x)) (ν.restrict Φ.source).completion) ∧
    (∫ y, g y ∂(ν.restrict Φ.target).completion) =
      ∫ x, |(fderiv ℝ Φ x).det| • g (Φ x) ∂(ν.restrict Φ.source).completion := by
  have h := Wave.jacobian_substitution ν Φ.open_source.measurableSet Φ.injOn
    (Wave.patch_derivative Φ.open_source hf Subset.rfl) 0 g
  rw [Φ.image_source_eq_target] at h
  let w := fun x : E ↦ |(fderiv ℝ Φ x).det| • g (Φ x)
  exact ⟨(integrable_completion_iff (μ := ν.restrict Φ.target) (f := g)).trans
      (h.2.2.1.trans (integrable_completion_iff (μ := ν.restrict Φ.source) (f := w)).symm),
    (integral_completion_eq (μ := ν.restrict Φ.target) (f := g)).trans
      (h.2.2.2.trans (integral_completion_eq (μ := ν.restrict Φ.source) (f := w)).symm)⟩

end Integration

section Limits

variable {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup G] {μ : Measure X} {ν : Measure Y}

/-- Section integrability also makes sense without a scalar action. -/
theorem integrable_section_ae [SFinite μ] [SFinite ν] {f : X × Y → G}
    (hf : Integrable f (μ.prod ν)) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x,y)) ν := hf.prod_right_ae

theorem measurable_real_version {u : X → ℝ} (hu : AEStronglyMeasurable u μ) :
    ∃ v : X → ℝ, Measurable v ∧ u =ᵐ[μ] v :=
  ⟨hu.mk u, hu.measurable_mk, hu.ae_eq_mk⟩

/-- Split the first (time) coordinate, including a zero-dimensional
spatial factor. -/
theorem measurePreserving_split_time (d : ℕ) :
    MeasurePreserving (prependTime d).symm volume (volume.prod volume) :=
  MeasurePreserving.symm (prependTime d).toHomeomorph.toMeasurableEquiv
    (measurePreserving_prependTime d)

/-- Fatou's inequality and its application to a nonnegative a.e. lower
bound. A finite right-hand side gives actual real integrability. -/
theorem fatou_nonnegative {g : ℕ → X → ℝ≥0∞} (hg : ∀ n, AEMeasurable (g n) μ)
    {h : X → ℝ} (hm : AEMeasurable h μ) (hn : 0 ≤ᵐ[μ] h)
    (hl : ∀ᵐ x ∂μ, ENNReal.ofReal (h x) ≤ liminf (fun n ↦ g n x) atTop) :
    (∫⁻ x, liminf (fun n ↦ g n x) atTop ∂μ) ≤ liminf (fun n ↦ ∫⁻ x, g n x ∂μ) atTop ∧
    (∫⁻ x, ENNReal.ofReal (h x) ∂μ) ≤ liminf (fun n ↦ ∫⁻ x, g n x ∂μ) atTop ∧
    (liminf (fun n ↦ ∫⁻ x, g n x ∂μ) atTop < ∞ →
      Integrable h μ ∧ ENNReal.ofReal (∫ x, h x ∂μ) = ∫⁻ x, ENNReal.ofReal (h x) ∂μ) := by
  have hF := lintegral_liminf_le' (u := atTop) hg
  have he := (lintegral_mono_ae hl).trans hF
  refine ⟨hF, he, fun hfin ↦ ?_⟩
  have hi : Integrable h μ := by
    refine (integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal (he.trans_lt hfin).ne).congr ?_
    exact hn.mono fun _ hx ↦ ENNReal.toReal_ofReal hx
  exact ⟨hi, ofReal_integral_eq_lintegral_ofReal hi hn⟩

theorem fatou_extended {g : ℕ → X → ℝ≥0∞} (hg : ∀ n, AEMeasurable (g n) μ) :
    (∫⁻ x, liminf (fun n ↦ g n x) atTop ∂μ) ≤ liminf (fun n ↦ ∫⁻ x, g n x ∂μ) atTop :=
  lintegral_liminf_le' hg

end Limits

end Curvature
