import Curvature.Measure.Coarea.NullFrame
import Curvature.Measure.Coarea.Temporal

/-!
# Coordinates and area weights for null disintegration

For sc:coarea:null-measures, normalize both splittings by Euclidean
volume. In the adapted domain the pulled-back area form is continuous
through time faces, whether or not the phase is optical.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting


theorem packLevel_volume : MeasurePreserving packLevel (volume.prod volume) volume := by
  have he : packLevel = prependTime 2 := by
    ext x i
    fin_cases i
    · exact (prependTime_first x.1 x.2).symm
    · exact (concat_natAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr x.1) x.2 (0 : Fin 2)).symm
    · exact (concat_natAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr x.1) x.2 (1 : Fin 2)).symm
  rw [he]
  exact measurePreserving_prependTime 2

section Continuity

open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M}

/-- Each entry of the coordinate form is continuous, including for a
coordinate domain relatively open at one of the caps. -/
theorem coordinate_entry (C : MetricCoordinates I M) (hg : SmoothMetric I g) (v w : E) :
    ContinuousOn (fun y => C.form g y v w) C.source := by
  intro y hy
  let a := C.toFun y
  let Y := MetricCoordinates.preferred I a
  let F := Y.invFun ∘ C.toFun
  let S := C.source ∩ C.toFun ⁻¹' Y.target
  have hx : y ∈ S := ⟨hy,mem_extChartAt_source _⟩
  have hn (z) (hz : z ∈ S) : C.toFun ⁻¹' Y.target ∈ 𝓝[C.source] z :=
    (C.parametrization.continuousOn z hz.1).preimage_mem_nhdsWithin
      (Y.target_open.mem_nhds hz.2)
  have hu : UniqueDiffOn ℝ S := fun z hz => (C.source_unique z hz.1).inter' (hn z hz)
  have hF : ContDiffOn ℝ 1 F S := contMDiffOn_iff_contDiffOn.mp
    (Y.coordinates.comp (C.parametrization.mono inter_subset_left) inter_subset_right)
  have hd := hF.continuousOn_fderivWithin hu le_rfl y hx
  obtain ⟨G,U,R⟩ := hg.local_extension a a (mem_extChartAt_source _)
  have HG : ContinuousAt G (F y) := R.metric.smooth.continuousOn.continuousAt
    (R.metric.isOpen.mem_nhds R.mem)
  have hG := HG.comp_continuousWithinAt (hF.continuousOn y hx)
  have hW : F ⁻¹' U ∈ 𝓝[S] y := (hF.continuousOn y hx).preimage_mem_nhdsWithin
    (R.metric.isOpen.mem_nhds R.mem)
  suffices HP : ContinuousWithinAt (fun z => C.form g z v w) S y from
    HP.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (hn _ hx))
  apply ((hG.clm_apply (hd.clm_apply (continuousWithinAt_const (b := v)))).clm_apply
    (hd.clm_apply (continuousWithinAt_const (b := w)))).congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [self_mem_nhdsWithin,hW] with z hz hU
  have ht : F z ∈ (extChartAt I a).target := Y.map_target' hz.2
  rw [C.form_transition Y g hz.2,
    ← ((C.transition_deriv Y hz.1 hz.2).mono inter_subset_left).fderivWithin (hu z hz)]
  change Y.form g (F z) _ _ = G (F z) _ _
  rw [MetricCoordinates.preferred_form I g a ht,R.agrees ⟨ht,hU⟩]

theorem SpacetimeChart.continuous_area {J : Time.Domain} {t u : M → ℝ}
    {D : E ≃L[ℝ] (ℝ × ℝ) × Plane} (X : SpacetimeChart I J t u D)
    (hg : SmoothMetric I g) : ContinuousOn (X.Jarea g) X.source := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have H (i j) : ContinuousOn (fun y => gram (X.areaForm g y) b.toBasis i j) X.source := by
    simp only [gram_apply]
    exact coordinate_entry X.metricCoordinates hg (SpacetimeChart.free D (b i))
      (SpacetimeChart.free D (b j))
  unfold SpacetimeChart.Jarea
  simp only [Matrix.det_fin_two]
  exact (((H _ _).mul (H _ _)).sub ((H _ _).mul (H _ _))).sqrt

end Continuity

end Curvature.Coarea
