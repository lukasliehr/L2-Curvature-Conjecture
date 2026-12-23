import Curvature.Angular.Frequency
import Curvature.Initial.RowHolder
import Curvature.ProductSlab.Background
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Background results for fixed-phase summation

Remark `st:improve2B:fixed:background`. Item (1) contains the norms, the completeness of `L^p`, the
density of simple functions, the approximation of integrable maps by finite-valued maps and the
Bochner integral of linear images. Item (2) collects Tonelli, the almost everywhere sections and the
limits of nonnegative integrals. Item (3) contains Hölder for normed fields, the triangle inequality
for finite sums and the strong measurability of maps into finite-dimensional spaces.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase.Background

open Angular (Space)

section Classes

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- The norm of `L^p` for finite p and the essential supremum for `p = ∞`. -/
theorem norm_classes (f : Lp E p μ) :
    (1 ≤ p → p ≠ ⊤ → ‖f‖ = (∫ x, ‖f x‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹) ∧
    (p = ⊤ → ENNReal.ofReal ‖f‖ = essSup (fun x => ‖f x‖ₑ) μ) := by
  refine ⟨fun h₁ h₂ => ?_,fun h => ?_⟩
  · have h₀ : p ≠ 0 := (zero_lt_one.trans_le h₁).ne'
    rw [Lp.norm_def,(Lp.memLp f).eLpNorm_eq_integral_rpow_norm h₀ h₂,ENNReal.toReal_ofReal]
    exact Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
  · subst h
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),eLpNorm_exponent_top]
    rfl

theorem complete_classes [CompleteSpace E] [Fact (1 ≤ p)] : CompleteSpace (Lp E p μ) :=
  inferInstance

/-- The classes of simple functions are dense for finite p. The simple representative is in `L^p`
and integrable on a set of finite measure which contains its support. -/
theorem simple_dense [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Dense {f : Lp E p μ | ∃ s : SimpleFunc X E, f =ᵐ[μ] s} ∧
    ∀ s : SimpleFunc X E, (∃ f : Lp E p μ, f =ᵐ[μ] s) → MemLp s p μ ∧ Integrable s μ := by
  have hs {s : SimpleFunc X E} (h : MemLp s p μ) : Integrable s μ :=
    (SimpleFunc.memLp_iff_integrable (zero_lt_one.trans_le Fact.out).ne' hp).mp h
  refine ⟨(Lp.simpleFunc.dense hp).mono ?_,fun s ⟨f,hf⟩ => ?_⟩
  · intro f hf
    exact ⟨Lp.simpleFunc.toSimpleFunc ⟨f,hf⟩,
      (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨f,hf⟩).symm⟩
  · have h : MemLp s p μ := (Lp.memLp f).ae_eq hf
    exact ⟨h,hs h⟩

/-- An integrable map is approximated in `L¹` by measurable maps with finitely many values. -/
theorem approximation [MeasurableSpace E] [BorelSpace E] {f : X → E} (hf : Integrable f μ) {ε : ℝ}
    (hε : 0 < ε) : ∃ g : X → E, Measurable g ∧ (range g).Finite ∧ Integrable g μ ∧
      ∫ x, ‖f x - g x‖ ∂μ ≤ ε := by
  obtain ⟨g,hg,hi⟩ := (memLp_one_iff_integrable.mpr hf).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
  have hi' := memLp_one_iff_integrable.mp hi
  refine ⟨g,g.measurable,g.finite_range,hi',?_⟩
  change ∫ x, ‖(f - g) x‖ ∂μ ≤ ε
  rw [integral_norm_eq_lintegral_enorm (hf.sub hi').1]
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  rw [eLpNorm_one_eq_lintegral_enorm] at hg
  exact hg.le

/-- A measurable map with finitely many values is integrable for a finite measure. -/
theorem finite_valued [MeasurableSpace E] [BorelSpace E] [IsFiniteMeasure μ] {g : X → E}
    (hg : Measurable g) (hr : (range g).Finite) : Integrable g μ :=
  (⟨g,fun x => hg (measurableSet_singleton x),hr⟩ : SimpleFunc X E).integrable_of_isFiniteMeasure

end Classes

section Bochner

variable {X 𝕜 B C : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B] [NormedAddCommGroup C] [NormedSpace 𝕜 C]
    [NormedSpace ℝ C] [CompleteSpace C]

/-- `∫ TF = T(∫ F)` for bounded linear T between real or complex Banach spaces. -/
theorem integral_linear (T : B →L[𝕜] C) {F : X → B} (hF : Integrable F μ) :
    Integrable (fun x => T (F x)) μ ∧ ∫ x, T (F x) ∂μ = T (∫ x, F x ∂μ) :=
  ⟨T.integrable_comp hF,T.integral_comp_comm hF⟩

omit [CompleteSpace B] in
theorem integral_norm (F : X → B) : ‖∫ x, F x ∂μ‖ ≤ ∫ x, ‖F x‖ ∂μ :=
  norm_integral_le_integral_norm F

end Bochner

section Nonnegative

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- A σ-finite measure is a countable sum of finite measures. -/
theorem sigma_finite [SigmaFinite ν] :
    ∃ m : ℕ → Measure Y, (∀ j, IsFiniteMeasure (m j)) ∧ ν = Measure.sum m :=
  ProductSlab.Background.sfinite_iff.mp inferInstance

/-- Relations almost everywhere for the product hold on almost every section. -/
theorem sections [SFinite ν] {Q : X × Y → Prop} (h : ∀ᵐ z ∂μ.prod ν, Q z) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, Q (x,y) := Measure.ae_ae_of_ae_prod h

/-- Time on a compact interval and Lebesgue measure on `ℝ³` are σ-finite. -/
theorem interval_space (a b : ℝ) : SigmaFinite ((volume : Measure ℝ).restrict (Icc a b)) ∧
    SigmaFinite (volume : Measure Space) := ⟨inferInstance,inferInstance⟩

/-- A density is inserted in the integrand. -/
theorem density {ρ : X → ℝ} (hρ : AEMeasurable ρ μ) (F : X → ℝ≥0∞) :
    ∫⁻ x, F x ∂(μ.withDensity fun x => ENNReal.ofReal (ρ x)) =
      ∫⁻ x, ENNReal.ofReal (ρ x) * F x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hρ.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) F

theorem series [Countable ι] {F : ι → X → ℝ≥0∞} (hF : ∀ j, AEMeasurable (F j) μ) :
    ∫⁻ x, ∑' j, F j x ∂μ = ∑' j, ∫⁻ x, F j x ∂μ := lintegral_tsum hF

/-- A measurable nonnegative function, in particular a sum, with finite integral is finite almost
everywhere. -/
theorem finite_ae {F : X → ℝ≥0∞} (hF : AEMeasurable F μ) (h : ∫⁻ x, F x ∂μ ≠ ⊤) :
    ∀ᵐ x ∂μ, F x < ⊤ := ae_lt_top' hF h

theorem finite_series [Countable ι] {F : ι → X → ℝ≥0∞} (hF : ∀ j, AEMeasurable (F j) μ)
    (h : ∑' j, ∫⁻ x, F j x ∂μ ≠ ⊤) : ∀ᵐ x ∂μ, ∑' j, F j x < ⊤ :=
  finite_ae (AEMeasurable.tsum hF) (by rwa [series hF])

/-- Fatou's lemma for almost everywhere measurable functions. -/
theorem fatou {F : ℕ → X → ℝ≥0∞} (hF : ∀ m, AEMeasurable (F m) μ) :
    ∫⁻ x, liminf (fun m => F m x) atTop ∂μ ≤ liminf (fun m => ∫⁻ x, F m x ∂μ) atTop :=
  lintegral_liminf_le' hF

end Nonnegative

section Fields

variable {X E F G ι : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {p q r : ℝ≥0∞}

/-- Hölder for products of scalars and for products of lengths. -/
theorem scalar_products {𝕜 : Type*} [RCLike 𝕜] (h : p⁻¹ + q⁻¹ = r⁻¹) {f g : X → 𝕜}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    (MemLp (fun x => f x * g x) r μ ∧ (eLpNorm (fun x => f x * g x) r μ).toReal ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal) ∧
    (MemLp (fun x => ‖f x‖ * ‖g x‖) r μ ∧ (eLpNorm (fun x => ‖f x‖ * ‖g x‖) r μ).toReal ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal) := by
  have h₁ := Initial.RowHolder.holder h hf hg (hf.1.mul hg.1)
    (.of_forall fun x => (norm_mul (f x) (g x)).le)
  have h₂ := Initial.RowHolder.holder h hf hg (hf.1.norm.mul hg.1.norm)
    (.of_forall fun x => (by simp : ‖‖f x‖ * ‖g x‖‖ ≤ ‖f x‖ * ‖g x‖))
  exact ⟨⟨h₁.1,h₁.2.2⟩,h₂.1,h₂.2.2⟩

theorem triangle (hp : 1 ≤ p) {f : ι → X → E} (s : Finset ι)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    eLpNorm (∑ i ∈ s, f i) p μ ≤ ∑ i ∈ s, eLpNorm (f i) p μ := eLpNorm_sum_le hf hp

theorem finite_dimensional [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {f : X → E} (hf : Measurable f) : StronglyMeasurable f := by
  haveI := FiniteDimensional.proper ℝ E
  exact hf.stronglyMeasurable

end Fields

end Curvature.ProductSlab.FixedPhase.Background
