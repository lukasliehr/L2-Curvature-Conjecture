import Curvature.Sequence.Holder.Measurability
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integral rules for extended norms

Items (B2), (B8), (B17), (B18), (B20) and (B21) of
`st:sequence:background`. All measures are arbitrary unless explicitly
specialized. In particular the Bochner identities on indicators and
constant multiples do not assume integrability.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sequence.Background

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

/-- (B2)(i)–(ii). -/
theorem real_integrals (s : Finset ι) (μ : Measure X) :
    (∀ f : ι → X → ℝ, (∀ i ∈ s, Integrable (f i) μ) →
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ) ∧
    (∀ (c : ℝ) (f : X → ℝ), (∫ x, c * f x ∂μ) = c * ∫ x, f x ∂μ) ∧
    (∀ f g : X → ℝ, Integrable f μ → Integrable g μ → f ≤ᵐ[μ] g →
      (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ) :=
  ⟨fun _ => integral_finsetSum s,integral_const_mul,fun _ _ => integral_mono_ae⟩

theorem monotone_integral {h : ℕ → X → ℝ≥0∞}
    (hm : ∀ i, Measurable (h i)) (hi : ∀ i x, h i x ≤ h (i+1) x) :
    (∫⁻ x, ⨆ i, h i x ∂μ) = ⨆ i, ∫⁻ x, h i x ∂μ :=
  lintegral_iSup hm (monotone_nat_of_le_succ hi)

theorem indicator_integrals (μ : Measure X) {U : Set X} (hU : MeasurableSet U) :
    (∀ f : X → ℝ, (∫ x, U.indicator f x ∂μ) = ∫ x in U, f x ∂μ) ∧
    (∀ h : X → ℝ≥0∞, (∫⁻ x, U.indicator h x ∂μ) = ∫⁻ x in U, h x ∂μ) ∧
    (∫⁻ x, U.indicator 1 x ∂μ) = μ U :=
  ⟨fun _ => integral_indicator hU,lintegral_indicator hU,lintegral_indicator_one hU⟩

/-- (B8)(i)–(ii), with both eventually quantified hypotheses of
filter dominated convergence. -/
theorem dominated_integrable {h G : X → ℝ} (hm : AEStronglyMeasurable h μ)
    (hi : Integrable G μ) (hb : ∀ᵐ x ∂μ, |h x| ≤ G x) : Integrable h μ :=
  hi.mono' hm hb

theorem dominated_limit {l : Filter ι} [l.IsCountablyGenerated]
    {H : ι → X → ℝ} {h G : X → ℝ} (hi : Integrable G μ)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (H i) μ)
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, |H i x| ≤ G x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => H i x) l (𝓝 (h x))) :
    Tendsto (fun i => ∫ x, H i x ∂μ) l (𝓝 (∫ x, h x ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence G hm hb hi ht

/-- (B8)(iii),(v). No measurability on either function is required
for the comparison, or on the integrand for scaling the measure. -/
theorem nonnegative_integrals (s : Finset ι) (μ : Measure X) :
    (∀ h : X → ℝ≥0∞, Measurable h → ((∫⁻ x, h x ∂μ) = 0 ↔ h =ᵐ[μ] 0)) ∧
    (∀ H : ι → X → ℝ≥0∞, (∀ i ∈ s, Measurable (H i)) →
      (∫⁻ x, ∑ i ∈ s, H i x ∂μ) = ∑ i ∈ s, ∫⁻ x, H i x ∂μ) ∧
    (∀ (c : ℝ≥0∞) (h : X → ℝ≥0∞), Measurable h →
      (∫⁻ x, c * h x ∂μ) = c * ∫⁻ x, h x ∂μ) ∧
    (∀ h k : X → ℝ≥0∞, h ≤ᵐ[μ] k → (∫⁻ x, h x ∂μ) ≤ ∫⁻ x, k x ∂μ) ∧
    (∀ (c : ℝ≥0∞) (h : X → ℝ≥0∞), (∫⁻ x, h x ∂c • μ) = c * ∫⁻ x, h x ∂μ) :=
  ⟨fun _ => lintegral_eq_zero_iff,fun _ => lintegral_finsetSum s,
    fun c _ => lintegral_const_mul c,fun _ _ => lintegral_mono_ae,lintegral_smul_measure⟩

theorem compact_finite [TopologicalSpace X] [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) : μ K < ⊤ := hK.measure_lt_top

/-- (B17). The dimension may be zero. -/
theorem euclidean_volume {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Fintype ι]
    (e : OrthonormalBasis ι ℝ H) :
    e.toBasis.addHaar = volume ∧ (volume : Measure H).IsAddHaarMeasure ∧
    (∀ K : Set H, IsCompact K → volume K < ⊤) ∧
    (∀ (v : H) (s : Set H), volume ((fun x => x+v) ⁻¹' s) = volume s) ∧
    (∀ U : Set H, IsOpen U → U.Nonempty → 0 < volume U) :=
  ⟨e.addHaar_eq_volume,inferInstance,fun _ h => h.measure_lt_top,
    measure_preimage_add_right volume,fun _ h => h.measure_pos volume⟩

theorem euclidean_basis (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H) :=
  ⟨stdOrthonormalBasis ℝ H⟩

theorem locally_integrable [TopologicalSpace X] {h : X → ℝ} (hi : Integrable h μ) :
    LocallyIntegrable h μ := hi.locallyIntegrable

/-- (B18). Essential supremum for arbitrary functions. -/
theorem essential_supremum (h : X → ℝ≥0∞) (μ : Measure X) :
    (∀ᵐ x ∂μ, h x ≤ essSup h μ) ∧
    (∀ c, (∀ᵐ x ∂μ, h x ≤ c) → essSup h μ ≤ c) :=
  ⟨ENNReal.ae_le_essSup _,fun c hc => essSup_le_of_ae_le c hc isCobounded_le_of_bot⟩

theorem real_integrable_iff {h : X → ℝ} (hm : Measurable h) :
    AEStronglyMeasurable h μ ∧ (Integrable h μ ↔ (∫⁻ x, ENNReal.ofReal |h x| ∂μ) < ⊤) :=
  ⟨hm.aestronglyMeasurable,⟨fun hi => (hasFiniteIntegral_iff_norm _).mp hi.2,
    fun hi => ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr hi⟩⟩⟩

theorem integrable_ops {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (a : ℝ) :
    Integrable (fun x => a * f x) μ ∧ Integrable (f-g) μ :=
  ⟨hf.const_mul a,hf.sub hg⟩

/-- (B20). Both extended quantities are finite before conversion. -/
theorem real_integral_parts {h : X → ℝ} (hi : Integrable h μ) :
    (∫⁻ x, ENNReal.ofReal (h x) ∂μ) < ⊤ ∧ (∫⁻ x, ENNReal.ofReal (-h x) ∂μ) < ⊤ ∧
    (∫ x, h x ∂μ) = (∫⁻ x, ENNReal.ofReal (h x) ∂μ).toReal -
      (∫⁻ x, ENNReal.ofReal (-h x) ∂μ).toReal ∧
    ((∀ᵐ x ∂μ, 0 ≤ h x) → (∫⁻ x, ENNReal.ofReal (-h x) ∂μ) = 0) := by
  have ha := (hasFiniteIntegral_iff_norm _).mp hi.2
  refine ⟨(lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (le_abs_self (h x)))).trans_lt ha,
    (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (neg_le_abs (h x)))).trans_lt ha,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,fun h => ?_⟩
  refine Eq.trans ?_ (lintegral_zero (μ := μ))
  exact lintegral_congr_ae (h.mono fun _ hx => ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx))

/-- (B21). Counting measure detects pointwise equality. -/
theorem counting [MeasurableSingletonClass X] (h : X → ℝ≥0∞) (s : Set X) :
    (∫⁻ x, h x ∂Measure.count) = ∑' x, h x ∧ (Measure.count s = 0 ↔ s = ∅) ∧
    essSup h Measure.count = ⨆ x, h x :=
  ⟨lintegral_count _,Measure.count_eq_zero_iff,essSup_count _⟩

end Curvature.Sequence.Background
