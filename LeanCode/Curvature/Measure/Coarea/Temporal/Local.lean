import Curvature.Measure.Coarea.Temporal.Density

/-!
# Temporal coarea in one C¹ chart

Extend the integrand times the spacetime density by zero outside the
open parameter domain. At each time its integral in the spatial variable
is exactly the lapse-weighted slice integral, including when that section
of the chart is empty.

See `st:coarea:temporal-density`.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea.TemporalChart

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ V)
    {e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × V)} (X : TemporalChart I t (split e))

def integrand (g : BilinearField I M) (f : M → ℝ≥0∞) : E → ℝ≥0∞ :=
  X.source.indicator fun z => f (X.toFun z) * ENNReal.ofReal (X.density a g z)

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E] {f : M → ℝ≥0∞}

include h

theorem integrand_measurable (hf : Measurable f) : Measurable (X.integrand a g f) := by
  have ht := (continuousOn_iff_continuous_restrict.mp X.parametrization.continuousOn).measurable
  have hw := (continuousOn_iff_continuous_restrict.mp
    (X.density_continuous a h.metric.toSmoothMetric)).measurable
  have hm := (hf.comp ht).mul hw.ennreal_ofReal
  classical
  exact hm.dite measurable_const X.source_open.measurableSet

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integrand_prod_measurable (hf : Measurable f) :
    Measurable (fun z : ℝ × V => X.integrand a g f ((split e).symm z)) :=
  (X.integrand_measurable h a hf).comp (split e).symm.continuous.measurable

variable [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem lintegral_section (hf : Measurable f) (hs : Function.support f ⊆ X.target) (r : ℝ) :
    (∫⁻ p, f p * ENNReal.ofReal (lapse I g t p) ∂h.slice b r) =
      ∫⁻ y : V, X.integrand a g f ((split e).symm (r,y)) := by
  let F (p : M) := f p * ENNReal.ofReal (lapse I g t p)
  have hF : Measurable F := hf.mul h.lapse_continuous.measurable.ennreal_ofReal
  by_cases hsec : (X.sectionSource r).Nonempty
  · obtain ⟨z,hz⟩ := hsec
    have hr : r ∈ J.carrier := by
      have hh := h.values (X.toFun ((split e).symm (r,z)))
      rwa [X.time _ hz,(split e).apply_symm_apply] at hh
    let s : J := ⟨r,hr⟩
    obtain ⟨x,hx⟩ := X.section_mem h s hz
    letI : Nonempty (P s) := ⟨x⟩
    let Y := X.sectionCoordinates h s
    have hsup : Function.support (F ∘ j s) ⊆ Y.target := by
      apply Function.support_subset_iff'.mpr
      intro q hq
      have hzero := Function.support_subset_iff'.mp hs (j s q) hq
      simp only [Function.comp_apply,F,hzero,zero_mul]
    have hμ := (h.slice_metric s).toSmoothMetric.volumeMeasure_restrict b Y
    have hloc := DensityChart.lintegral_chart (X := Y.weighted b (h.slice_metric s).toSmoothMetric) (μ := h.sliceVolume b s) hμ
      (hF.comp (h.embedding s).continuous.measurable) hsup
    rw [h.lintegral_slice b s hF]
    erw [hloc]
    change (∫⁻ y in X.sectionSource r, F (j s (Y.toFun y)) *
      ENNReal.ofReal (Y.density b (inducedField 𝓘(ℝ,V) I (j s) g) y)) = _
    rw [← lintegral_indicator (X.section_open r).measurableSet]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ X.sectionSource r
    · have hxy : (split e).symm (r,y) ∈ X.source := hy
      rw [indicator_of_mem hy,integrand,indicator_of_mem hxy,X.density_section h b a s hy,
        ENNReal.ofReal_mul (h.lapse_pos _).le,← mul_assoc]
      have he : j s (Y.toFun y) = _ := X.section_apply h s hy
      rw [he]
    · have hxy : (split e).symm (r,y) ∉ X.source := hy
      rw [indicator_of_notMem hy,integrand,indicator_of_notMem hxy]
  · have he (y : V) : X.integrand a g f ((split e).symm (r,y)) = 0 :=
      indicator_of_notMem (s := X.source) (a := (split e).symm (r,y)) (fun hy => hsec ⟨y,hy⟩) _
    simp only [he,lintegral_zero]
    by_cases hr : r ∈ J.carrier
    · let s : J := ⟨r,hr⟩
      rw [h.lintegral_slice b s hF]
      have hz (x : P s) : f (j s x) = 0 := by
        apply Function.support_subset_iff'.mp hs
        intro hx
        letI : Nonempty (P s) := ⟨x⟩
        exact hsec ⟨_,(X.sectionMap h s).map_target (x := x) hx⟩
      simp [F,hz]
    · rw [h.slice_outside b hr,lintegral_zero_measure]

include a in
theorem measurable_section (hf : Measurable f) (hs : Function.support f ⊆ X.target) :
    Measurable (fun r : ℝ => ∫⁻ p, f p * ENNReal.ofReal (lapse I g t p) ∂h.slice b r) := by
  simp_rw [X.lintegral_section h a b hf hs]
  exact (X.integrand_prod_measurable h a hf).lintegral_prod_right'

variable [SecondCountableTopology M]

theorem coarea (hf : Measurable f) (hs : Function.support f ⊆ X.target) :
    (∫⁻ p, f p ∂h.dV a) =
      ∫⁻ r : ℝ, ∫⁻ p, f p * ENNReal.ofReal (lapse I g t p) ∂h.slice b r := by
  have hμ : (h.dV a).restrict X.target = (X.weighted a h.metric.toSmoothMetric).localMeasure := by
    rw [TemporalSlab.dV,Measure.restrict_restrict_of_subset X.subset]
    exact h.metric.toSmoothMetric.volumeMeasure_restrict a X.toMetricCoordinates
  have he : (∫⁻ p, f p ∂h.dV a) = ∫⁻ z, X.integrand a g f z := by
    rw [DensityChart.lintegral_chart (X := X.weighted a h.metric.toSmoothMetric) hμ hf hs,integrand,lintegral_indicator X.source_open.measurableSet]
    rfl
  have hm := MeasurePreserving.symm (split e).toHomeomorph.toMeasurableEquiv (split_volume e)
  rw [he,← hm.lintegral_comp (X.integrand_measurable h a hf)]
  change (∫⁻ z, X.integrand a g f ((split e).symm z) ∂volume.prod volume) = _
  rw [lintegral_prod _ (X.integrand_prod_measurable h a hf).aemeasurable]
  exact lintegral_congr fun r => (X.lintegral_section h a b hf hs r).symm

end Curvature.Coarea.TemporalChart
