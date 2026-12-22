import Curvature.Measure.Coarea.Regular.Density
import Curvature.Measure.Coarea.Regular.Measures

/-!
# Regular coarea in one adapted chart

Theorem 30.14 (`sc:coarea:regular-level`), single-chart step.
Extend the entire weighted integrand by zero from the open chart
image. Its integral on every free coordinate section is the actual
weighted surface integral, including when that section is empty.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Coarea

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace RegularLevel

variable {g : BilinearField 𝓘(ℝ,E) M} {U : Set M} {u : M → ℝ}
    (h : RegularLevel g U u)

local notation "V" => Free E
local notation "J" => 𝓘(ℝ,Free E)
local notation "b" => EuclideanSpace.basisFun (Fin (finrank ℝ E - 1)) ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : OrthonormalBasis ι ℝ E)

variable (X : h.Folio) {f : M → ℝ≥0∞}

def integrand (f : M → ℝ≥0∞) : E → ℝ≥0∞ :=
  X.chart.target.indicator (fun z => f (X.chart.symm z) *
    ENNReal.ofReal ((MetricCoordinates.fromAtlas X.smooth).density a g z))

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

omit [SecondCountableTopology M] in
theorem integrand_measurable [MeasurableSpace E] [BorelSpace E] (hf : Measurable f) :
    Measurable (h.integrand a X f) := by
  have ht := X.chart.continuousOn_symm.restrict.measurable
  have hw := (Coarea.density_continuous a h.metric X.smooth).restrict.measurable
  classical
  exact ((hf.comp ht).mul hw.ennreal_ofReal).dite measurable_const X.chart.open_target.measurableSet

theorem lintegral_section (hf : Measurable f) (hs : Function.support f ⊆ X.chart.source)
    (s : ℝ) :
    (∫⁻ p, f p ∂h.slice s) = ∫⁻ y : V, h.integrand a X f (h.split.symm (s,y)) := by
  rw [h.lintegral_slice s hf]
  by_cases hn : (X.slice s).target.Nonempty
  · obtain ⟨z,hz⟩ := hn
    letI := (h.embedded s).charted
    letI := (h.embedded s).manifold
    let q : level U u s := ⟨_,(X.slice s).inverse_mem hz⟩
    let T := MetricCoordinates.fromAtlas (X.slice_atlas (h.embedded s) q)
    let G := fun p : level U u s => f p.val * ENNReal.ofReal (h.lapse p.val)
    have hG : Measurable G :=
      (hf.comp measurable_subtype_coe).mul (h.measurable_lapse s).ennreal_ofReal
    have hu : Function.support G ⊆ T.target := by
      refine Function.support_subset_iff'.mpr fun p hp => ?_
      exact (congrArg (· * _) (Function.support_subset_iff'.mp hs p.val hp)).trans (zero_mul _)
    have hl := (h.induced s).toSmoothMetric.lintegral_volumeMeasure b T hG hu
    refine hl.trans ?_
    have ht : MeasurableSet T.source := (X.slice s).target_open.measurableSet
    rw [← lintegral_indicator ht]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ (X.slice s).target
    · have hxy : h.split.symm (s,y) ∈ X.chart.target := hy
      have hy' : y ∈ T.source := hy
      have he : (T.toFun y).val = X.chart.symm (h.split.symm (s,y)) :=
        (X.slice s).inverseParam_apply q hy
      have hd : (MetricCoordinates.fromAtlas X.smooth).density a g (h.split.symm (s,y)) =
          h.lapse (X.chart.symm (h.split.symm (s,y))) *
          T.density b (inducedField J I (Subtype.val : level U u s → M) g) y :=
        h.density_eq a X s q hy
      rw [indicator_of_mem hy',integrand,indicator_of_mem hxy,hd,
        ENNReal.ofReal_mul (h.lapse_pos (X.subset (X.chart.map_target hxy))).le,← mul_assoc]
      unfold G
      rw [he]
    · have hxy : h.split.symm (s,y) ∉ X.chart.target := hy
      have hy' : y ∉ T.source := hy
      rw [indicator_of_notMem hy',integrand,indicator_of_notMem hxy]
  · have he (y : V) : h.integrand a X f (h.split.symm (s,y)) = 0 :=
      indicator_of_notMem (s := X.chart.target) (a := h.split.symm (s,y))
        (fun hy => hn ⟨y,hy⟩) _
    have hz (q : level U u s) : f q.val = 0 :=
      Function.support_subset_iff'.mp hs q.val fun hq =>
        hn ⟨_,(X.slice s).maps_project (z := q) hq⟩
    simp [he,hz]

variable [MeasurableSpace E] [BorelSpace E]

theorem local_coarea (hf : Measurable f) (hs : Function.support f ⊆ X.chart.source) :
    Measurable (fun s : ℝ => ∫⁻ p, f p ∂h.slice s) ∧
    (∫⁻ p, f p ∂h.metric.volumeMeasure a) = ∫⁻ s : ℝ, ∫⁻ p, f p ∂h.slice s := by
  have hm : Measurable (fun z : ℝ × V => h.integrand a X f (h.split.symm z)) :=
    (h.integrand_measurable a X hf).comp h.split.symm.continuous.measurable
  simp_rw [h.lintegral_section a X hf hs]
  refine ⟨hm.lintegral_prod_right',?_⟩
  have he : (∫⁻ p, f p ∂h.metric.volumeMeasure a) = ∫⁻ z, h.integrand a X f z := by
    rw [h.metric.toSmoothMetric.lintegral_volumeMeasure a
      (MetricCoordinates.fromAtlas X.smooth) hf hs,integrand,
      lintegral_indicator X.chart.open_target.measurableSet]
    rfl
  have hp := MeasurePreserving.symm h.split.toHomeomorph.toMeasurableEquiv
    (TemporalChart.split_volume h.frame)
  rw [he,← hp.lintegral_comp (h.integrand_measurable a X hf)]
  change (∫⁻ z, h.integrand a X f (h.split.symm z) ∂volume.prod volume) = _
  exact lintegral_prod _ hm.aemeasurable

end RegularLevel
end Curvature.Coarea
