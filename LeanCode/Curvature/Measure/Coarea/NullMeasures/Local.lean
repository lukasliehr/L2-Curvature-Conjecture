import Curvature.Measure.Coarea.NullMeasures.Section

/-!
# Borel area integrals with both parameters free

The chart test in sc:coarea:null-measures (i) is made before any
exceptional times can be discarded. The section weight is extended by
zero from the actual relative chart domain.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped Function ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {f : M → ℝ≥0∞}

namespace SpacetimeChart

variable {D : E ≃L[ℝ] (ℝ × ℝ) × Plane} (X : SpacetimeChart I J t u D)

def areaIntegrand (g : BilinearField I M) (f : M → ℝ≥0∞) : E → ℝ≥0∞ :=
  X.source.indicator fun z => f (X.toFun z) * ENNReal.ofReal (X.Jarea g z)

theorem measurable_areaIntegrand [MeasurableSpace E] [BorelSpace E] (hg : SmoothMetric I g)
    (hf : Measurable f) : Measurable (X.areaIntegrand g f) := by
  have ht := (continuousOn_iff_continuous_restrict.mp X.parametrization.continuousOn).measurable
  have hw := (continuousOn_iff_continuous_restrict.mp (X.continuous_area hg)).measurable
  have hm := (hf.comp ht).mul hw.ennreal_ofReal
  classical
  exact hm.dite measurable_const X.metricCoordinates.source_measurable

variable [FiniteDimensional ℝ V]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)]
    [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)]

theorem section_integrand (hf : Measurable f) (hs : Function.support f ⊆ X.target)
    (r s : ℝ) :
    (∫⁻ p, f p ∂h.sectionMeasure r s) =
      ∫⁻ y : Plane, X.areaIntegrand g f (D.symm ((r,s),y)) := by
  rw [X.lintegral_section h hf hs,← lintegral_indicator (X.area_measurable r s)]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ X.areaSource r s
  · rw [indicator_of_mem hy, areaIntegrand, indicator_of_mem
      (show D.symm ((r,s),y) ∈ X.source from hy)]
  · rw [indicator_of_notMem hy, areaIntegrand, indicator_of_notMem
      (show D.symm ((r,s),y) ∉ X.source from hy)]

include X in
theorem section_measurable (hf : Measurable f) (hs : Function.support f ⊆ X.target) :
    Measurable (fun z : ℝ × ℝ => ∫⁻ p, f p ∂h.sectionMeasure z.1 z.2) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  simp_rw [X.section_integrand h hf hs]
  exact ((X.measurable_areaIntegrand h.metric.toSmoothMetric hf).comp
    D.symm.continuous.measurable).lintegral_prod_right'

end SpacetimeChart

namespace NullSetting

variable [FiniteDimensional ℝ V]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)]
    [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)]

variable [SecondCountableTopology M]

omit [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)]
    [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)] in
/-- One countable disjoint refinement works for all sections, including
the ones on the caps. -/
theorem chart_partition [Nonempty M] :
    ∃ B : ℕ → Set M, (∀ n, MeasurableSet (B n)) ∧ Pairwise (Disjoint on B) ∧
      (⋃ n, B n) = univ ∧
      ∀ n, ∃ X : SpacetimeChart I J t u h.spacetimeSplit, B n ⊆ X.target := by
  let U := fun X : SpacetimeChart I J t u h.spacetimeSplit => X.target
  have hc : ⋃ X, U X = univ := eq_univ_of_forall fun p => mem_iUnion.mpr (h.adapted _ p)
  obtain ⟨k,hk⟩ := countable_open_cover (U := U) (fun X => X.target_open) hc
  let W := fun n => U (k n)
  refine ⟨disjointed W,MeasurableSet.disjointed (fun n => (k n).target_open.measurableSet),
    disjoint_disjointed W,iUnion_disjointed.trans hk, fun n => ⟨k n,disjointed_subset W n⟩⟩

theorem measurable_lintegral_section (hf : Measurable f) :
    Measurable (fun z : ℝ × ℝ => ∫⁻ p, f p ∂h.sectionMeasure z.1 z.2) := by
  cases isEmpty_or_nonempty M with
  | inl he =>
    have H : ∀ μ : Measure M, μ = 0 := fun μ => by
      ext A _
      rw [Set.eq_empty_of_isEmpty A,measure_empty,measure_empty]
    simp only [H,lintegral_zero_measure]
    exact measurable_const
  | inr hn =>
    obtain ⟨B,hB,hd,hc,hX⟩ := h.chart_partition
    have H (μ : Measure M) : (∫⁻ p, f p ∂μ) = ∑' n, ∫⁻ p, (B n).indicator f p ∂μ := by
      simp_rw [lintegral_indicator (hB _)]
      rw [← lintegral_iUnion hB hd, hc, setLIntegral_univ]
    simp_rw [H]
    apply Measurable.tsum
    intro n
    obtain ⟨X,hx⟩ := hX n
    exact X.section_measurable h (hf.indicator (hB n)) (support_indicator_subset.trans hx)

theorem measurable_sectionMeasure :
    Measurable (fun z : ℝ × ℝ => h.sectionMeasure z.1 z.2) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  convert h.measurable_lintegral_section (measurable_const.indicator hA :
      Measurable (A.indicator (1 : M → ℝ≥0∞))) using 1
  exact funext fun _ => (lintegral_indicator_one hA).symm

end NullSetting
end Curvature.Coarea
