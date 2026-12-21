import Curvature.Geometry.MetricDefinitions.SpatialMeasure
import Curvature.Measure.Divergence.Integral
import Curvature.Measure.Dilation
import Curvature.Measure.ChartDensity

/-!
# Borel volume and null sets on a chart

The measure identities in `st:fd006-1:chart-volume` use the actual
coordinate map in both directions. Its arbitrary extension off its
open source is only required to be measurable for the restricted measure.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Coarea

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} {χ : OpenPartialHomeomorph M E}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (hg : IsRiemannian 𝓘(ℝ,E) g) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)


include hg in
omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem density_formula {y : E} (hy : y ∈ χ.target) :
    ((MetricCoordinates.fromAtlas hχ).density b g) y = √(Chart.gram (Atlas.coefficients χ g y) b.toBasis).det := by
  rw [hg.chart_density b _ hy,MetricCoordinates.fromAtlas_form hχ g hy]

include hg in
omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem density_positive {y : E} (hy : y ∈ χ.target) : 0 < ((MetricCoordinates.fromAtlas hχ).density b g) y :=
  (MetricCoordinates.fromAtlas hχ).density_pos b hg.toSmoothMetric hy

include hg in
theorem density_continuous : ContinuousOn ((MetricCoordinates.fromAtlas hχ).density b g) χ.target :=
  (MetricCoordinates.fromAtlas hχ).density_continuous b hg.toSmoothMetric

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SecondCountableTopology M] in
private theorem preimage_measurable {A : Set E} (hA : MeasurableSet A) :
    MeasurableSet (χ ⁻¹' A ∩ χ.source) := by
  rw [inter_comm,← Subtype.image_preimage_coe]
  exact MeasurableSet.subtype_image χ.open_source.measurableSet
    (χ.continuousOn.restrict.measurable hA)

/-- Euclidean volume on the chart target weighted by the metric density. -/
abbrev weightedVolume (b : OrthonormalBasis ι ℝ E)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (g : BilinearField 𝓘(ℝ,E) M) :=
  (volume.restrict χ.target).withDensity (fun y => ENNReal.ofReal
    ((MetricCoordinates.fromAtlas hχ).density b g y))

theorem map_chart_volume :
    (hg.volumeMeasure b |>.restrict χ.source).map χ =
      weightedVolume b hχ g := by
  unfold weightedVolume
  ext A hA
  have he : χ '' (χ ⁻¹' A ∩ χ.source) = A ∩ χ.target := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      exact ⟨hx,χ.map_source hx'⟩
    · rintro ⟨hy,hy'⟩
      exact ⟨χ.symm y, ⟨by simpa only [mem_preimage,χ.right_inv hy'],χ.map_target hy'⟩,χ.right_inv hy'⟩
  rw [Measure.map_apply_of_aemeasurable (χ.continuousOn.aemeasurable χ.open_source.measurableSet) hA,
    Measure.restrict_apply' χ.open_source.measurableSet,
    hg.volumeMeasure_chart b (MetricCoordinates.fromAtlas hχ) (preimage_measurable hA)
      inter_subset_right, withDensity_apply _ hA, Measure.restrict_restrict hA]
  exact congrArg (fun S => ∫⁻ y in S, ENNReal.ofReal ((MetricCoordinates.fromAtlas hχ).density b g y)) he


include hg in
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem chart_volume_ac :
    weightedVolume b hχ g ≪ volume.restrict χ.target ∧
      volume.restrict χ.target ≪ weightedVolume b hχ g := by
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' ?_ ?_⟩
  · exact ((density_continuous b hg hχ).aemeasurable χ.open_target.measurableSet).ennreal_ofReal
  · filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
    exact (ENNReal.ofReal_pos.mpr (density_positive b hg hχ hy)).ne'

include hg in
omit [SecondCountableTopology M] in
theorem chart_symm_aemeasurable : AEMeasurable χ.symm (weightedVolume b hχ g) :=
  (χ.continuousOn_symm.aemeasurable χ.open_target.measurableSet).mono_ac (chart_volume_ac b hg hχ).1

theorem map_chart_symm : (weightedVolume b hχ g).map χ.symm = (hg.volumeMeasure b).restrict χ.source := by
  have hi := chart_symm_aemeasurable b hg hχ
  rw [← map_chart_volume b hg hχ] at hi ⊢
  rw [hi.map_map_of_aemeasurable (χ.continuousOn.aemeasurable χ.open_source.measurableSet)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact (ae_restrict_mem χ.open_source.measurableSet).mono fun _ hx => χ.left_inv hx

include hχ in
/-- Neither the subset nor its image needs to be Borel. -/
theorem chart_null_iff {A : Set M} (hs : A ⊆ χ.source) :
    hg.volumeMeasure b A = 0 ↔ volume (χ '' A) = 0 := by
  constructor
  · intro hn
    have hm : ((weightedVolume b hχ g).map χ.symm) A = 0 := by
      rw [map_chart_symm b hg hχ,Measure.restrict_eq_self _ hs,hn]
    have hv := (chart_volume_ac b hg hχ).2
      (Measure.preimage_null_of_map_null (chart_symm_aemeasurable b hg hχ) hm)
    rw [Measure.restrict_apply' χ.open_target.measurableSet,inter_comm,
      ← χ.image_eq_target_inter_inv_preimage hs] at hv
    exact hv
  · intro hn
    have hm : (((hg.volumeMeasure b).restrict χ.source).map χ) (χ '' A) = 0 := by
      rw [map_chart_volume b hg hχ]
      apply (chart_volume_ac b hg hχ).1
      rw [Measure.restrict_apply' χ.open_target.measurableSet]
      exact measure_mono_null inter_subset_left hn
    have hv := Measure.preimage_null_of_map_null
      (χ.continuousOn.aemeasurable χ.open_source.measurableSet) hm
    rw [Measure.restrict_apply' χ.open_source.measurableSet] at hv
    exact measure_mono_null (subset_inter (subset_preimage_image χ A) hs) hv

theorem volume_open_pos {V : Set M} (ho : IsOpen V) (hne : V.Nonempty) :
    0 < hg.volumeMeasure b V := by
  obtain ⟨x,hx⟩ := hne
  let ψ := chartAt E x
  have hψ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) x
  have hs : V ∩ ψ.source ⊆ ψ.source := inter_subset_right
  have hp := ψ.isOpen_image_of_subset_source (ho.inter ψ.open_source) hs
  have hn := hp.measure_pos volume ⟨ψ x,x,⟨hx,mem_chart_source _ _⟩,rfl⟩
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr
    (mt (chart_null_iff b hg hψ hs).mp hn.ne')) (measure_mono inter_subset_left)

theorem chart_volume_properties :
    SigmaFinite (hg.volumeMeasure b) ∧ SigmaFinite (hg.spatialVolume b) ∧
    ∀ K : Set M, IsCompact K → hg.volumeMeasure b K < ⊤ ∧ hg.spatialVolume b K < ⊤ := by
  obtain ⟨_,hk,hfin⟩ := hg.volumeMeasure_properties b
  letI := hfin
  exact ⟨hfin,(measurePreserving_from_completion _).sigmaFinite,
    fun K hK => ⟨hk K hK,by rw [hg.spatialVolume_apply]; exact hk K hK⟩⟩

include hχ in
theorem chart_completed_null_iff {A : Set M} (hs : A ⊆ χ.source) :
    hg.spatialVolume b A = 0 ↔ (volume : Measure E).completion (χ '' A) = 0 := by
  rw [hg.spatialVolume_apply,Measure.completion_apply]
  exact chart_null_iff b hg hχ hs

include hg in
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem completed_coordinates_iff (A : Set E) :
    NullMeasurableSet A (weightedVolume b hχ g) ↔ NullMeasurableSet A (volume.restrict χ.target) :=
  ⟨fun h => h.mono_ac (chart_volume_ac b hg hχ).2,fun h => h.mono_ac (chart_volume_ac b hg hχ).1⟩

private theorem completion_descent {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    {s : Set Z} (hs : MeasurableSet s) {f : Z → ℝ}
    (hf : IntegrableOn (α := NullMeasurableSpace Z m) f s m.completion) :
    IntegrableOn f s m := by
  have hh := hf.integrable_indicator (show MeasurableSet (α := NullMeasurableSpace Z m) s from
    hs.nullMeasurableSet)
  obtain ⟨v,_,he,hv,_⟩ := exists_integrable_representative_of_completion (μ := m) hh
  exact (integrable_indicator_iff hs).mp (hv.congr he.symm)

include hχ in
theorem chart_integral {f : M → ℝ} (hf : IntegrableOn f χ.source (hg.volumeMeasure b)) :
    let w := fun y => √(Chart.gram (Atlas.coefficients χ g y) b.toBasis).det * f (χ.symm y)
    IntegrableOn w χ.target volume ∧
      (∫ x in χ.source, f x ∂hg.volumeMeasure b) = ∫ y in χ.target, w y := by
  intro w
  let ρ := fun y => ENNReal.ofReal ((MetricCoordinates.fromAtlas hχ).density b g y)
  have he : AEMeasurable ρ (volume.restrict χ.target) :=
    ((density_continuous b hg hχ).aemeasurable χ.open_target.measurableSet).ennreal_ofReal
  have hi : ∀ᵐ y ∂volume.restrict χ.target, ρ y < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hw : (fun y => (ρ y).toReal • f (χ.symm y)) =ᵐ[volume.restrict χ.target] w := by
    filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
    dsimp only [ρ,w]
    rw [ENNReal.toReal_ofReal (density_positive b hg hχ hy).le,density_formula b hg hχ hy,
      smul_eq_mul]
  have hm := chart_symm_aemeasurable b hg hχ
  have hm' : Integrable f ((weightedVolume b hχ g).map χ.symm) := by
    rw [map_chart_symm b hg hχ]
    exact hf
  have hcomp := (integrable_map_measure hm'.1 hm).mp hm'
  have H := integral_map hm hm'.1
  rw [map_chart_symm b hg hχ] at H
  exact ⟨((integrable_withDensity_iff_integrable_smul₀' he hi).mp hcomp).congr hw,
    H.trans ((integral_withDensity_eq_integral_toReal_smul₀ he hi (f ∘ χ.symm)).trans
      (integral_congr_ae hw))⟩

include hχ in
theorem chart_integral_completion {f : M → ℝ}
    (hf : IntegrableOn (α := hg.spatialSpace b) f χ.source (hg.spatialVolume b)) :
    let w := fun y => √(Chart.gram (Atlas.coefficients χ g y) b.toBasis).det * f (χ.symm y)
    IntegrableOn (α := NullMeasurableSpace E volume) w χ.target volume.completion ∧
    (∫ x in χ.source, f x ∂hg.spatialVolume b) = ∫ y in χ.target, w y ∂volume.completion := by
  intro w
  have h := completion_descent (m := hg.volumeMeasure b) χ.open_source.measurableSet hf
  obtain ⟨hw,he⟩ := chart_integral b hg hχ h
  obtain ⟨hi,hi'⟩ := integral_restrict_completion χ.open_target.measurableSet hw
  exact ⟨hi,(integral_restrict_completion χ.open_source.measurableSet h).2.trans
    (he.trans hi'.symm)⟩

end Curvature.Coarea
