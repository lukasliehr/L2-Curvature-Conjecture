import Curvature.Optical.ShortNull.Slab.Section
import Curvature.Optical.ShortNull.Surface.Area

/-!
# The two measures of a short null slab

Definition `st:short-null:setting` (2). The unweighted measure is the pushforward of
`ρ_τ dτ dy` and the weighted one, `ν_L`, that of `n ρ_τ dτ dy`. Both integrate over the
sections by Tonelli, so they do not depend on the chart, and both give the caps zero mass.
The comparison of extended Lebesgue norms holds for every field with a pointwise length.
-/

open Filter MeasureTheory Set Manifold Module
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat.Plane (X)

section Push

variable {α β ε : Type*} [MeasurableSpace α] [MeasurableSpace β] {s : Set α} {φ : α → β}
    {μ : Measure α} (hs : MeasurableSet s) (hφ : MeasurableEmbedding (s.restrict φ))
    (hμ : ∀ᵐ x ∂μ, x ∈ s)
include hs hφ hμ

theorem push_aemeasurable : AEMeasurable φ μ := by
  have h := aemeasurable_restrict_of_measurable_subtype (μ := μ) (f := φ) hs hφ.measurable
  rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- The pushforward by a map which is an embedding on a set of full measure. -/
theorem push_eq : μ.map φ = (μ.comap ((↑) : s → α)).map (s.restrict φ) := by
  have h : (μ.comap ((↑) : s → α)).map (↑) = μ := by
    rw [map_comap_subtype_coe hs,Measure.restrict_eq_self_of_ae_mem hμ]
  have hm := push_aemeasurable hs hφ hμ
  conv_lhs => rw [← h]
  exact AEMeasurable.map_map_of_aemeasurable (h.symm ▸ hm) measurable_subtype_coe.aemeasurable

theorem push_ae {q : β → Prop} : (∀ᵐ y ∂(μ.map φ), q y) ↔ ∀ᵐ x ∂μ, q (φ x) := by
  have h : (μ.comap ((↑) : s → α)).map (↑) = μ := by
    rw [map_comap_subtype_coe hs,Measure.restrict_eq_self_of_ae_mem hμ]
  rw [push_eq hs hφ hμ,hφ.ae_map_iff]
  conv_rhs => rw [← h]
  exact ((MeasurableEmbedding.subtype_coe hs).ae_map_iff (p := fun x => q (φ x))).symm

/-- Extended Lebesgue norms are read in the chart, without a measurability hypothesis. -/
theorem push_eLpNorm [TopologicalSpace ε] [ContinuousENorm ε] (F : β → ε) (p : ℝ≥0∞) :
    eLpNorm F p (μ.map φ) = eLpNorm (F ∘ φ) p μ := by
  have h : (μ.comap ((↑) : s → α)).map (↑) = μ := by
    rw [map_comap_subtype_coe hs,Measure.restrict_eq_self_of_ae_mem hμ]
  rw [push_eq hs hφ hμ,hφ.eLpNorm_map_measure]
  conv_rhs => rw [← h]
  exact ((MeasurableEmbedding.subtype_coe hs).eLpNorm_map_measure (g := F ∘ φ)).symm

end Push

namespace Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {t₀ t₁ C C' : ℝ} (S : Slab I g t t₀ t₁ C) [MeasurableSpace M] [BorelSpace M]

local notation "D" => Strip t₀ t₁

/-- The measure `ρ_τ dτ dy` on the closed strip. -/
def chartMeasure : Measure (ℝ × X) :=
  (volume.restrict D).withDensity fun z => ENNReal.ofReal (S.ρ z)

/-- The measure `n ρ_τ dτ dy` on the closed strip. -/
def chartNull : Measure (ℝ × X) :=
  (volume.restrict D).withDensity fun z => ENNReal.ofReal (lapse I g t (S.Ψ z) * S.ρ z)

/-- The unweighted measure of the null hypersurface. -/
def measure : Measure M := S.chartMeasure.map S.Ψ

/-- The weighted measure `ν_L`. -/
def nullMeasure : Measure M := S.chartNull.map S.Ψ

/-- The area of the section `P_τ`. -/
def areaAt (τ : ℝ) : Measure M :=
  ((volume : Measure X).withDensity fun y => ENNReal.ofReal (S.ρ (τ,y))).map fun y => S.Ψ (τ,y)

omit [BorelSpace M] in
/-- `μ_{P_τ}` is the induced area of the embedded surface `P_τ`. -/
theorem areaAt_eq {τ : ℝ} (hτ : τ ∈ Icc t₀ t₁) : S.areaAt τ = (S.chart hτ).area := by
  rw [areaAt,SurfaceChart.area,Heat.Plane.Comparable.μ]
  simp only [S.chart_density hτ]
  rfl

omit [MeasurableSpace M] [BorelSpace M] in
theorem measurable_strip : MeasurableSet (Strip t₀ t₁) := measurableSet_Icc.prod .univ

omit [MeasurableSpace M] [BorelSpace M] in
theorem density_measurable : AEMeasurable (fun z => ENNReal.ofReal (S.ρ z))
    (volume.restrict D) :=
  (S.ρ_smooth.continuousOn.aemeasurable measurable_strip).ennreal_ofReal

omit [MeasurableSpace M] [BorelSpace M] in
theorem weight_measurable :
    AEMeasurable (fun z => ENNReal.ofReal (lapse I g t (S.Ψ z) * S.ρ z)) (volume.restrict D) :=
  ((S.lapse_smooth.continuousOn.mul S.ρ_smooth.continuousOn).aemeasurable
    measurable_strip).ennreal_ofReal

theorem Ψ_measurable : AEMeasurable S.Ψ (volume.restrict D) :=
  S.smooth.continuousOn.aemeasurable measurable_strip

include S in
theorem lapse_measurable : Measurable (lapse I g t) :=
  (Coarea.scalar_contMDiff S.ambient.smooth_lapse).continuous.measurable

theorem lintegral_push {w : ℝ × X → ℝ≥0∞} (hw : AEMeasurable w (volume.restrict D))
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(((volume.restrict D).withDensity w).map S.Ψ) =
      ∫⁻ z in D, f (S.Ψ z) * w z := by
  rw [lintegral_map' hf.aemeasurable
    (S.Ψ_measurable.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact (lintegral_withDensity_eq_lintegral_mul₀ hw
    (hf.comp_aemeasurable S.Ψ_measurable)).trans (lintegral_congr fun z => mul_comm _ _)

/-- Integration with respect to the unweighted measure. -/
theorem lintegral_measure {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂S.measure = ∫⁻ z in D, f (S.Ψ z) * ENNReal.ofReal (S.ρ z) :=
  S.lintegral_push S.density_measurable hf

/-- Integration with respect to `ν_L`. -/
theorem lintegral_null {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂S.nullMeasure =
      ∫⁻ z in D, f (S.Ψ z) * ENNReal.ofReal (lapse I g t (S.Ψ z) * S.ρ z) :=
  S.lintegral_push S.weight_measurable hf

/-- `ν_L` has density n with respect to the unweighted measure. -/
theorem nullMeasure_eq :
    S.nullMeasure = S.measure.withDensity fun p => ENNReal.ofReal (lapse I g t p) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ S.lapse_measurable.ennreal_ofReal hf,
    S.lintegral_measure (S.lapse_measurable.ennreal_ofReal.mul hf),S.lintegral_null hf]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (S.lapse_pos _).le]
  ring

/-- Tonelli: the unweighted measure integrates the section areas over the time interval. -/
theorem lintegral_sections {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂S.measure = ∫⁻ τ in Icc t₀ t₁, ∫⁻ q, f q ∂S.areaAt τ := by
  have hm : AEMeasurable (fun z => f (S.Ψ z) * ENNReal.ofReal (S.ρ z))
      (((volume : Measure ℝ).restrict (Icc t₀ t₁)).prod (volume : Measure X)) := by
    have h := (hf.comp_aemeasurable S.Ψ_measurable).mul S.density_measurable
    rwa [Strip,ClosedData.cylinder,Measure.volume_eq_prod,← Measure.prod_restrict,
      Measure.restrict_univ] at h
  rw [S.lintegral_measure hf,Strip,ClosedData.cylinder,Measure.volume_eq_prod,
    ← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod _ hm]
  refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
  rw [S.areaAt_eq hτ,(S.chart hτ).lintegral_area hf]
  refine lintegral_congr fun y => ?_
  rw [S.chart_density hτ]
  rfl

/-- The weighted formula `∫ f dν_L = ∫_J ∫_{P_τ} n f dμ_{P_τ} dτ`. -/
theorem lintegral_null_sections {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂S.nullMeasure =
      ∫⁻ τ in Icc t₀ t₁, ∫⁻ q, ENNReal.ofReal (lapse I g t q) * f q ∂S.areaAt τ := by
  rw [S.nullMeasure_eq,
    lintegral_withDensity_eq_lintegral_mul _ S.lapse_measurable.ennreal_ofReal hf,
    S.lintegral_sections (S.lapse_measurable.ennreal_ofReal.mul hf)]
  rfl

/-- Both measures depend only on the hypersurface, not on its transported chart. -/
theorem measure_unique (S' : Slab I g t t₀ t₁ C') (h : S.carrier = S'.carrier) :
    S.measure = S'.measure ∧ S.nullMeasure = S'.nullMeasure := by
  have ha (τ : ℝ) (hτ : τ ∈ Icc t₀ t₁) : S.areaAt τ = S'.areaAt τ := by
    have hc : S.cross τ = S'.cross τ := congrArg (· ∩ t ⁻¹' {τ}) h
    rw [S.areaAt_eq hτ,S'.areaAt_eq hτ]
    generalize S'.chart hτ = Q
    revert Q
    rw [← hc]
    exact fun Q => (S.chart hτ).area_eq Q
  have hm : S.measure = S'.measure := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [S.lintegral_sections hf,S'.lintegral_sections hf]
    exact setLIntegral_congr_fun measurableSet_Icc fun τ hτ => by simp only [ha τ hτ]
  exact ⟨hm,by rw [S.nullMeasure_eq,S'.nullMeasure_eq,hm]⟩

/-- Single times carry no mass, in particular neither cap does. -/
theorem time_null (τ : ℝ) :
    S.measure (t ⁻¹' {τ}) = 0 ∧ S.nullMeasure (t ⁻¹' {τ}) = 0 := by
  have hm : MeasurableSet (t ⁻¹' {τ}) :=
    (Coarea.scalar_contMDiff S.ambient.clock).continuous.measurable (measurableSet_singleton τ)
  have h : S.measure (t ⁻¹' {τ}) = 0 := by
    have hc := withDensity_absolutelyContinuous (volume.restrict D)
      fun z => ENNReal.ofReal (S.ρ z)
    rw [measure,chartMeasure,Measure.map_apply_of_aemeasurable (S.Ψ_measurable.mono_ac hc) hm]
    refine hc ?_
    rw [Measure.restrict_apply' measurable_strip]
    refine measure_mono_null (t := ({τ} : Set ℝ) ×ˢ (univ : Set X)) (fun z hz =>
      ⟨(S.over_time z hz.2).symm.trans hz.1,trivial⟩) ?_
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_singleton,zero_mul]
  exact ⟨h,by rw [S.nullMeasure_eq]; exact withDensity_absolutelyContinuous _ _ h⟩

end Slab
end Curvature.Optical.ShortNull
