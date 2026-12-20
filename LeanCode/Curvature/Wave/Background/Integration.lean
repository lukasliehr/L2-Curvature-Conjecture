import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Product integration and substitution in wave estimates

Part 4, Remark 18.1 (`st:wave:background`), product measures, calculus (a)
and the convergence statements of (c). Bochner integrals are the library's
total integral on normed spaces. Integrability is recorded separately.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Curvature.Wave

section Fubini

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {ν : Measure Y}

/-- The s-finiteness condition used for both iterated integrals. -/
theorem finite_measure_decomposition (μ : Measure X) [SigmaFinite μ] :
    SFinite μ ∧ ∃ m : ℕ → Measure X, (∀ n, IsFiniteMeasure (m n)) ∧ μ = Measure.sum m :=
  ⟨inferInstance, SFinite.out'⟩

variable [SFinite μ] [SFinite ν] {f : X × Y → E}

/-- Both section assertions, outer integrability and the two Fubini
equalities for the very same product representative. -/
theorem product_integrals (hf : Integrable f (μ.prod ν)) :
    (∀ᵐ x ∂μ, Integrable (fun y ↦ f (x,y)) ν) ∧
    (∀ᵐ y ∂ν, Integrable (fun x ↦ f (x,y)) μ) ∧
    Integrable (fun x ↦ ∫ y, f (x,y) ∂ν) μ ∧
    Integrable (fun y ↦ ∫ x, f (x,y) ∂μ) ν ∧
    (∫ z, f z ∂μ.prod ν) = (∫ x, ∫ y, f (x,y) ∂ν ∂μ) ∧
    (∫ z, f z ∂μ.prod ν) = ∫ y, ∫ x, f (x,y) ∂μ ∂ν :=
  ⟨hf.prod_right_ae, hf.prod_left_ae, hf.integral_prod_left, hf.integral_prod_right,
    integral_prod f hf, integral_prod_symm f hf⟩

theorem stronglyMeasurable_sections (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun x ↦ ∫ y, f (x,y) ∂ν) ∧
    StronglyMeasurable (fun y ↦ ∫ x, f (x,y) ∂μ) :=
  ⟨hf.integral_prod_right', hf.integral_prod_left'⟩

theorem aestronglyMeasurable_sections (hf : AEStronglyMeasurable f (μ.prod ν)) :
    AEStronglyMeasurable (fun x ↦ ∫ y, f (x,y) ∂ν) μ ∧
    AEStronglyMeasurable (fun y ↦ ∫ x, f (x,y) ∂μ) ν :=
  ⟨hf.integral_prod_right', hf.prod_swap.integral_prod_right'⟩

end Fubini

section Substitution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {Φ : E → E}

/-- All three substitution formulas under the within-set derivative
hypothesis, with no regularity or integrability requirement on the integrands. -/
theorem jacobian_substitution (μ : Measure E) [μ.IsAddHaarMeasure] (hs : MeasurableSet s)
    (hi : InjOn Φ s) {A : E → E →L[ℝ] E}
    (hA : ∀ x ∈ s, HasFDerivWithinAt Φ (A x) s x) (g : E → ℝ≥0∞) (f : E → F) :
    MeasurableSet (Φ '' s) ∧
    (∫⁻ y in Φ '' s, g y ∂μ) = (∫⁻ x in s, ENNReal.ofReal |(A x).det| * g (Φ x) ∂μ) ∧
    (IntegrableOn f (Φ '' s) μ ↔ IntegrableOn (fun x ↦ |(A x).det| • f (Φ x)) s μ) ∧
    (∫ y in Φ '' s, f y ∂μ) = ∫ x in s, |(A x).det| • f (Φ x) ∂μ :=
  ⟨measurable_image_of_fderivWithin hs hA hi,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hA hi g,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hA hi f,
    integral_image_eq_integral_abs_det_fderiv_smul μ hs hA hi f⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On a Borel patch of an open domain, the ordinary derivative works
within the patch. This also covers the entire domain. -/
theorem patch_derivative {U : Set E} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hs : s ⊆ U) : ∀ x ∈ s, HasFDerivWithinAt Φ (fderiv ℝ Φ x) s x :=
  fun _ hx ↦ ((hΦ.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt
    one_ne_zero).hasFDerivAt.hasFDerivWithinAt

end Substitution

section Convergence

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X}

/-- Monotone convergence for extended sizes, allowing infinite limits. -/
theorem increasing_integral (μ : Measure X) {f : ℕ → X → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hm : ∀ x, Monotone (fun n ↦ f n x)) :
    (∫⁻ x, ⨆ n, f n x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ :=
  lintegral_iSup hf fun _ _ h x ↦ hm x h

/-- Filter form with eventual joint hypotheses. -/
theorem dominated_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → X → E} {f : X → E} {B : X → ℝ} (hB : Integrable B μ)
    (hu : ∀ᶠ i in l, AEStronglyMeasurable (u i) μ ∧ ∀ᵐ x ∂μ, ‖u i x‖ ≤ B x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun i ↦ u i x) l (𝓝 (f x))) :
    Tendsto (fun i ↦ ∫ x, u i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence B (hu.mono fun _ h ↦ h.1)
    (hu.mono fun _ h ↦ h.2) hB hl

theorem dominated_integral_seq {u : ℕ → X → E} {f : X → E} {B : X → ℝ}
    (hB : Integrable B μ) (hu : ∀ i, AEStronglyMeasurable (u i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖u i x‖ ≤ B x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun i ↦ u i x) atTop (𝓝 (f x))) :
    Tendsto (fun i ↦ ∫ x, u i x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  dominated_integral hB (.of_forall fun i ↦ ⟨hu i, hb i⟩) hl

end Convergence

end Curvature.Wave
