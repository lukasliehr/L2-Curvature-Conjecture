import Curvature.Measure.Kernels.ProductSections

/-!
# Iterated integrals and subtype measures

Item (9) of Remark `st:a17-oriented-gram:background`, one theorem for each group of facts. The
measurable sections of a product with values in a finite-dimensional space and the test for
absolute integrability are `Curvature.Measure.Kernels.product_sections`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.OrientedGram

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- An s-finite measure is a countable sum of finite measures. Finite measures are σ-finite and
σ-finite measures are s-finite. -/
theorem finiteness_classes :
    (SFinite μ ↔ ∃ m : ℕ → Measure X, (∀ n, IsFiniteMeasure (m n)) ∧ μ = Measure.sum m) ∧
      (IsFiniteMeasure μ → SigmaFinite μ) ∧ (SigmaFinite μ → SFinite μ) :=
  ⟨⟨fun h => h.out',fun h => ⟨h⟩⟩,fun _ => inferInstance,fun _ => inferInstance⟩

/-- Tonelli's theorem for a.e. measurable extended functions, with `x` outermost for s-finite `ν`,
and with `y` outermost if `μ` is also s-finite. -/
theorem tonelli_orders [SFinite ν] {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    ∫⁻ z, f z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ ∧
      (SFinite μ → ∫⁻ z, f z ∂μ.prod ν = ∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν) :=
  ⟨lintegral_prod f hf,fun _ => lintegral_prod_symm f hf⟩

/-- Tonelli's theorem for measurable functions. -/
theorem tonelli_measurable [SFinite ν] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ ∧
      (SFinite μ → ∫⁻ z, f z ∂μ.prod ν = ∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν) :=
  tonelli_orders hf.aemeasurable

section Normed

variable [NormedAddCommGroup E]

/-- The Bochner integrals of the sections of a strongly measurable function are strongly
measurable. -/
theorem section_measurable [SFinite ν] [NormedSpace ℝ E] {A : X × Y → E}
    (hA : StronglyMeasurable A) : StronglyMeasurable fun x => ∫ y, A (x,y) ∂ν :=
  hA.integral_prod_right'

/-- The characterization of integrability on the product by the sections. -/
theorem integrable_sections [SFinite ν] {A : X × Y → E} (hA : AEStronglyMeasurable A (μ.prod ν)) :
    Integrable A (μ.prod ν) ↔ (∀ᵐ x ∂μ, Integrable (fun y => A (x,y)) ν) ∧
      Integrable (fun x => ∫ y, ‖A (x,y)‖ ∂ν) μ :=
  integrable_prod_iff hA

/-- Fubini's theorem. The integrals of the sections in `y` are integrable for s-finite `ν`. If `μ`
is also s-finite, the sections in `x` are integrable for a.e. `y`, their integrals are integrable,
and the product integral is the iterated integral in both orders. -/
theorem fubini_orders [SFinite ν] [NormedSpace ℝ E] {A : X × Y → E}
    (hA : Integrable A (μ.prod ν)) :
    Integrable (fun x => ∫ y, A (x,y) ∂ν) μ ∧
    (SFinite μ → (∀ᵐ y ∂ν, Integrable (fun x => A (x,y)) μ) ∧
      Integrable (fun y => ∫ x, A (x,y) ∂μ) ν ∧
      ∫ z, A z ∂μ.prod ν = ∫ x, ∫ y, A (x,y) ∂ν ∂μ ∧
      ∫ z, A z ∂μ.prod ν = ∫ y, ∫ x, A (x,y) ∂μ ∂ν) :=
  ⟨hA.integral_prod_left,fun _ => ⟨hA.prod_left_ae,hA.integral_prod_right,integral_prod A hA,
    integral_prod_symm A hA⟩⟩

/-- Exchanging the variables and the factors preserves the total integral of every function. -/
theorem integral_exchange [SFinite μ] [SFinite ν] [NormedSpace ℝ E] (A : X × Y → E) :
    ∫ z, A z.swap ∂ν.prod μ = ∫ z, A z ∂μ.prod ν :=
  integral_prod_swap A

/-- The pullback `μ_C` of a measure to a measurable subset `C`. Its value on `D` is `μ(ι(D))`, and
integrals against it are the integrals over `C`. -/
theorem subset_measure [NormedSpace ℝ E] {C : Set X} (hC : MeasurableSet C) :
    (∀ D : Set C, μ.comap ((↑) : C → X) D = μ ((↑) '' D)) ∧
    (∀ f : X → ℝ≥0∞, ∫⁻ x : C, f x ∂μ.comap (↑) = ∫⁻ x in C, f x ∂μ) ∧
    ∀ f : X → E, ∫ x : C, f x ∂μ.comap (↑) = ∫ x in C, f x ∂μ :=
  ⟨comap_subtype_coe_apply hC μ,lintegral_subtype_comap hC,integral_subtype_comap hC⟩

end Normed

end Curvature.Aggregation.OrientedGram
