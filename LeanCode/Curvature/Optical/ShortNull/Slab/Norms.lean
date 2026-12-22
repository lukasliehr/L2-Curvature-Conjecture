import Curvature.Optical.ShortNull.Slab.Measure

/-!
# Lebesgue norms on a short null slab

Definition `st:short-null:setting` (2), the comparison `st:short-null:measures`. The norms are
those of the pointwise length of a field, scalar or tensorial, with values in `[0,∞]`. Both
measures are carried by the hypersurface and have the null sets of Lebesgue measure in the
chart. The lower bound of the lapse is needed only on the hypersurface.
-/

open Filter MeasureTheory Set Manifold Module
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull.Slab
open Heat.Plane (X)

variable {E H M ε : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {t₀ t₁ C : ℝ} (S : Slab I g t t₀ t₁ C) [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace ε] [ContinuousENorm ε]

local notation "D" => Strip t₀ t₁

/-- The first inequality of `st:short-null:measures`, without a lower bound of the lapse. -/
theorem null_le : S.nullMeasure ≤ S.measure := by
  have hc : S.chartNull ≤ S.chartMeasure := by
    refine withDensity_mono ((ae_restrict_iff' measurable_strip).mpr (.of_forall fun z hz => ?_))
    exact ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (S.ρ_pos hz).le (S.lapse_mem hz).2)
  exact Measure.map_mono_of_aemeasurable hc
    (S.Ψ_measurable.mono_ac (withDensity_absolutelyContinuous _ _))

theorem eLpNorm_null_le (F : M → ε) (p : ℝ≥0∞) :
    eLpNorm F p S.nullMeasure ≤ eLpNorm F p S.measure := eLpNorm_mono_measure F S.null_le

theorem measure_le {m : ℝ} (hm : 0 < m) (h : ∀ p ∈ S.carrier, m ≤ lapse I g t p) :
    S.measure ≤ (ENNReal.ofReal m)⁻¹ • S.nullMeasure := by
  have hc : S.chartMeasure ≤ (ENNReal.ofReal m)⁻¹ • S.chartNull := by
    rw [chartMeasure,chartNull,← withDensity_smul' _ _
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne')]
    refine withDensity_mono ((ae_restrict_iff' measurable_strip).mpr (.of_forall fun z hz => ?_))
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [← ENNReal.ofReal_inv_of_pos hm,← ENNReal.ofReal_mul (inv_pos.mpr hm).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (S.ρ_pos hz).le ?_
    rw [← div_eq_inv_mul,one_le_div hm]
    exact h _ (S.mem hz)
  have ha : AEMeasurable S.Ψ S.chartNull :=
    S.Ψ_measurable.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [measure,nullMeasure,← Measure.map_smul]
  exact Measure.map_mono_of_aemeasurable hc (ha.smul_measure _)

/-- The second inequality of `st:short-null:measures`, with the factor `n_*^{-1/p}`. -/
theorem eLpNorm_le_null {m : ℝ} (hm : 0 < m) (h : ∀ p ∈ S.carrier, m ≤ lapse I g t p)
    (F : M → ε) (p : ℝ≥0∞) :
    eLpNorm F p S.measure ≤
      ENNReal.ofReal (m ^ (-(1 / p.toReal))) * eLpNorm F p S.nullMeasure := by
  refine (eLpNorm_le_of_measure_le_smul (S.measure_le hm h)).trans_eq ?_
  rw [smul_eq_mul,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.inv_rpow,
    ENNReal.ofReal_rpow_of_pos hm,Real.rpow_neg hm.le,
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hm _)]

/-- For `0 < p < ∞` the norm is the root of the integral of `|F|^p` with the chart density. -/
theorem eLpNorm_eq {F : M → ε} (hF : Measurable fun p => ‖F p‖ₑ) {p : ℝ≥0∞} (hp : p ≠ 0)
    (hp' : p ≠ ⊤) :
    eLpNorm F p S.measure =
        (∫⁻ z in D, ‖F (S.Ψ z)‖ₑ ^ p.toReal * ENNReal.ofReal (S.ρ z)) ^ (1 / p.toReal) ∧
      eLpNorm F p S.nullMeasure = (∫⁻ z in D, ‖F (S.Ψ z)‖ₑ ^ p.toReal *
        ENNReal.ofReal (lapse I g t (S.Ψ z) * S.ρ z)) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',
    S.lintegral_measure (hF.pow_const _),S.lintegral_null (hF.pow_const _)]
  exact ⟨rfl,rfl⟩

section Support

variable [SecondCountableTopology M]

theorem measurableEmbedding : MeasurableEmbedding ((Strip t₀ t₁).restrict S.Ψ) := by
  haveI := I.t1Space M
  haveI : PolishSpace (Strip t₀ t₁) :=
    (isClosed_Icc.prod isClosed_univ).polishSpace
  exact S.embedding.continuous.measurable.measurableEmbedding S.embedding.injective

theorem carrier_measurable : MeasurableSet S.carrier := by
  have h := S.measurableEmbedding.measurableSet_range
  rwa [range_restrict,S.image] at h

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem chart_ae : (∀ᵐ z ∂S.chartMeasure, z ∈ D) ∧ ∀ᵐ z ∂S.chartNull, z ∈ D :=
  ⟨(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurable_strip),
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurable_strip)⟩

/-- Null sets of both measures are the null sets of the chart. -/
theorem ae_measure {q : M → Prop} :
    ((∀ᵐ p ∂S.measure, q p) ↔ ∀ᵐ z ∂volume.restrict D, q (S.Ψ z)) ∧
      ((∀ᵐ p ∂S.nullMeasure, q p) ↔ ∀ᵐ z ∂volume.restrict D, q (S.Ψ z)) := by
  have hw (w : ℝ × X → ℝ) (hw : AEMeasurable (fun z => ENNReal.ofReal (w z)) (volume.restrict D))
      (hp : ∀ z ∈ D, 0 < w z) : (∀ᵐ z ∂(volume.restrict D).withDensity
        (fun z => ENNReal.ofReal (w z)), q (S.Ψ z)) ↔ ∀ᵐ z ∂volume.restrict D, q (S.Ψ z) := by
    rw [ae_withDensity_iff' hw]
    refine eventually_congr ((ae_restrict_iff' measurable_strip).mpr (.of_forall fun z hz => ?_))
    exact ⟨fun h => h (ENNReal.ofReal_pos.mpr (hp z hz)).ne',fun h _ => h⟩
  constructor
  · rw [measure,push_ae measurable_strip S.measurableEmbedding S.chart_ae.1]
    exact hw _ S.density_measurable fun z hz => S.ρ_pos hz
  · rw [nullMeasure,push_ae measurable_strip S.measurableEmbedding S.chart_ae.2]
    exact hw _ S.weight_measurable fun z hz => mul_pos (S.lapse_pos _) (S.ρ_pos hz)

theorem null_sets : ae S.nullMeasure = ae S.measure :=
  Filter.ext fun _ => S.ae_measure.2.trans S.ae_measure.1.symm

theorem measure_carrier : S.measure S.carrierᶜ = 0 ∧ S.nullMeasure S.carrierᶜ = 0 := by
  have h : ∀ᵐ z ∂volume.restrict D, S.Ψ z ∈ S.carrier :=
    (ae_restrict_mem measurable_strip).mono fun z hz => S.mem hz
  exact ⟨S.ae_measure.1.mpr h,S.ae_measure.2.mpr h⟩

/-- The norms in the chart, for every field and exponent. -/
theorem eLpNorm_chart (F : M → ε) (p : ℝ≥0∞) :
    eLpNorm F p S.measure = eLpNorm (F ∘ S.Ψ) p S.chartMeasure ∧
      eLpNorm F p S.nullMeasure = eLpNorm (F ∘ S.Ψ) p S.chartNull :=
  ⟨push_eLpNorm measurable_strip S.measurableEmbedding S.chart_ae.1 F p,
    push_eLpNorm measurable_strip S.measurableEmbedding S.chart_ae.2 F p⟩

end Support
end Curvature.Optical.ShortNull.Slab
