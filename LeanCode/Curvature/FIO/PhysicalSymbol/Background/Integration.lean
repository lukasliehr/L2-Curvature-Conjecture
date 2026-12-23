import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration conventions for the angular reduction

Remark `st:error:physical-symbol:background`, items (3), (4), (6) and (20). The theorems collect
the orders of integration for extended and for Bochner integrals, the Hölder inequality in the
extended order, measurable representatives and the facts on finite-dimensional spaces, each with
the s-finiteness and measurability hypotheses stated there. Item (22) is in the module `Radial`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.FIO.PhysicalSymbol.Background

section Extended

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- Item (3), the inner integrals of a jointly measurable function. Only the measure of the inner
variable has to be s-finite. -/
theorem inner_measurable {F : X × Y → ℝ≥0∞} (hF : Measurable F) :
    (∀ [SFinite ν], Measurable fun x => ∫⁻ y, F (x,y) ∂ν) ∧
      ∀ [SFinite μ], Measurable fun y => ∫⁻ x, F (x,y) ∂μ :=
  ⟨by intro _; exact hF.lintegral_prod_right',by intro _; exact hF.lintegral_prod_left'⟩

/-- Item (3), a σ-finite measure is s-finite, and so is a countable sum of finite measures. -/
theorem sfinite_examples : (∀ [SigmaFinite ν], SFinite ν) ∧
    ∀ m : ℕ → Measure Y, (∀ n, IsFiniteMeasure (m n)) → SFinite (Measure.sum m) :=
  ⟨inferInstance,fun _ _ => inferInstance⟩

/-- Item (3), the iterated integrals of an almost everywhere measurable function. -/
theorem iterated {F : X × Y → ℝ≥0∞} (hF : AEMeasurable F (μ.prod ν)) [SFinite ν] :
    ∫⁻ z, F z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, F (x,y) ∂ν ∂μ ∧
      ∀ [SFinite μ], ∫⁻ z, F z ∂μ.prod ν = ∫⁻ y, ∫⁻ x, F (x,y) ∂μ ∂ν :=
  ⟨lintegral_prod F hF,lintegral_prod_symm F hF⟩

/-- Item (3), monotonicity, also with a bounded weight. -/
theorem weighted_mono {F G : X → ℝ≥0∞} (h : ∀ x, F x ≤ G x) :
    ∫⁻ x, F x ∂μ ≤ ∫⁻ x, G x ∂μ ∧
      ∀ (w : X → ℝ≥0∞) (C : ℝ≥0∞), C < ⊤ → (∀ x, w x ≤ C) →
        (∀ x, w x * F x ≤ w x * G x ∧ w x * G x ≤ C * G x) ∧
        ∫⁻ x, w x * F x ∂μ ≤ ∫⁻ x, w x * G x ∂μ ∧
        ∫⁻ x, w x * G x ∂μ ≤ C * ∫⁻ x, G x ∂μ := by
  refine ⟨lintegral_mono h,fun w C hC hw => ?_⟩
  have h1 (x) : w x * F x ≤ w x * G x := mul_le_mul_right (h x) _
  have h2 (x) : w x * G x ≤ C * G x := mul_le_mul_left (hw x) _
  exact ⟨fun x => ⟨h1 x,h2 x⟩,lintegral_mono h1,
    (lintegral_mono h2).trans_eq (lintegral_const_mul' _ _ hC.ne)⟩

/-- Item (3), the integral on a measurable set. -/
theorem restricted {A : Set X} (hA : MeasurableSet A) (F : X → ℝ≥0∞) :
    ∫⁻ x in A, F x ∂μ = ∫⁻ x, A.indicator F x ∂μ ∧ ∫⁻ x in A, F x ∂μ ≤ ∫⁻ x, F x ∂μ := by
  have h : ∫⁻ x in A, F x ∂μ = ∫⁻ x, A.indicator F x ∂μ := (lintegral_indicator hA F).symm
  exact ⟨h,h.trans_le (lintegral_mono (indicator_le_self A F))⟩

/-- Item (4), the Hölder and the Cauchy--Schwarz inequality for extended integrals. -/
theorem holder {F G : X → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    (∀ r s : ℝ, 1 < r → 1 < s → 1/r + 1/s = 1 →
      ∫⁻ x, F x * G x ∂μ ≤
        (∫⁻ x, F x ^ r ∂μ) ^ (1/r) * (∫⁻ x, G x ^ s ∂μ) ^ (1/s)) ∧
      ∫⁻ x, F x * G x ∂μ ≤
        (∫⁻ x, F x ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) * (∫⁻ x, G x ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) :=
  ⟨fun _ _ hr _ h => ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.holderConjugate_iff.mpr ⟨hr,by simpa only [one_div] using h⟩) hF hG,
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hF hG⟩

/-- Item (6), a measurable representative in a pseudometrizable Borel target. -/
theorem representative {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {f : X → Z} (hf : AEStronglyMeasurable f μ) :
    ∃ g : X → Z, Measurable g ∧ f =ᵐ[μ] g := ⟨hf.mk f,hf.measurable_mk,hf.ae_eq_mk⟩

/-- Item (6) for real and complex Lebesgue classes with a finite exponent. -/
theorem class_representative {p : ℝ≥0∞} (_hp : p < ⊤) :
    (∀ f : Lp ℝ p μ, ∃ g : X → ℝ, Measurable g ∧ f =ᵐ[μ] g) ∧
      ∀ f : Lp ℂ p μ, ∃ g : X → ℂ, Measurable g ∧ f =ᵐ[μ] g :=
  ⟨fun f => representative (Lp.memLp f).aestronglyMeasurable,
    fun f => representative (Lp.memLp f).aestronglyMeasurable⟩

/-- Item (6), both iterated Bochner integrals. -/
theorem iterated_bochner {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SFinite μ]
    [SFinite ν] {F : X × Y → V} (hF : Integrable F (μ.prod ν)) :
    ∫ z, F z ∂μ.prod ν = ∫ x, ∫ y, F (x,y) ∂ν ∂μ ∧
      ∫ z, F z ∂μ.prod ν = ∫ y, ∫ x, F (x,y) ∂μ ∂ν :=
  ⟨integral_prod F hF,integral_prod_symm F hF⟩

end Extended

section Finite

/-- Item (20), topology and linear maps of a finite-dimensional normed space. -/
theorem finite_dimensional (𝕜 : Type*) [RCLike 𝕜] (V : Type*) [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] :
    CompleteSpace V ∧ ProperSpace V ∧ SecondCountableTopology V ∧
      ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] (L : V →ₗ[𝕜] W), Continuous L := by
  haveI : ProperSpace V := FiniteDimensional.proper 𝕜 V
  exact ⟨FiniteDimensional.complete 𝕜 V,inferInstance,inferInstance,
    fun W _ _ L => L.continuous_of_finiteDimensional⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Item (20), measurable functions into a second countable space are strongly measurable. -/
theorem strongly_measurable {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {f : X → Z} (hf : Measurable f) : StronglyMeasurable f := hf.stronglyMeasurable

variable {V : Type*} [NormedAddCommGroup V]

/-- Item (20), the meaning of Bochner integrability. -/
theorem integrable_iff {f : X → V} :
    Integrable f μ ↔ AEStronglyMeasurable f μ ∧ ∫⁻ x, ‖f x‖ₑ ∂μ < ⊤ :=
  and_congr Iff.rfl hasFiniteIntegral_iff_enorm

variable [NormedSpace ℝ V]

/-- Item (20), linearity of the Bochner integral over the reals and over the complex numbers. -/
theorem integral_linear :
    (∀ f g : X → V, Integrable f μ → Integrable g μ →
      ∫ x, (f x + g x) ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ) ∧
    (∀ (c : ℝ) (f : X → V), ∫ x, c • f x ∂μ = c • ∫ x, f x ∂μ) ∧
    ∀ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (c : ℂ) (f : X → H),
      ∫ x, c • f x ∂μ = c • ∫ x, f x ∂μ :=
  ⟨fun _ _ hf hg => integral_add hf hg,fun c f => integral_smul c f,
    fun _ _ _ c f => integral_smul c f⟩

/-- Item (20), almost everywhere equality preserves integrability and the integral. -/
theorem integral_ae {f g : X → V} (h : f =ᵐ[μ] g) :
    (Integrable f μ → Integrable g μ) ∧ ∫ x, f x ∂μ = ∫ x, g x ∂μ :=
  ⟨fun hf => hf.congr h,integral_congr_ae h⟩

/-- Item (20), continuous linear maps between Banach spaces commute with the integral. -/
theorem integral_map {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace V]
    [CompleteSpace W] (L : V →L[ℝ] W) {f : X → V} (hf : Integrable f μ) :
    ∫ x, L (f x) ∂μ = L (∫ x, f x ∂μ) := L.integral_comp_comm hf

/-- Item (20), the bound of the integral by the integral of the norm. -/
theorem integral_norm_le (f : X → V) : ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
  norm_integral_le_integral_norm f

end Finite

end Curvature.FIO.PhysicalSymbol.Background
