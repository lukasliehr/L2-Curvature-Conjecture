import Curvature.Measure.ChartDensity.Metric
import Curvature.Measure.ChartDensity.Integration
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Absolute metric volume

Part 4, Lemma 19.22 (`st:fm021-2:chart-density`), and Part 6, Proposition
30.9 (`sc:coarea:volume`). The smooth atlas determines the measure. A
second chart can be merely C¹ and need not belong to the initial cover.
The same construction works for a metric of either signature.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Manifold Topology

noncomputable section

namespace Curvature

/-- A coordinate face is a proper linear subspace. Empty-dimensional
models have no coordinate index at which to impose a face. -/
theorem coordinate_plane_null {d : ℕ} (i : Fin d) :
    volume {y : EuclideanSpace ℝ (Fin d) | y i = 0} = 0 := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) i
  have hn : LinearMap.ker L.toLinearMap ≠ ⊤ := by
    intro he
    have h : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker L.toLinearMap :=
      he.symm ▸ Submodule.mem_top
    change (EuclideanSpace.single i (1 : ℝ)) i = 0 at h
    simp at h
  exact Measure.addHaar_submodule volume _ hn

theorem halfSpace_boundary_null (d : ℕ) [NeZero d] :
    volume (frontier (range (𝓡∂ d))) = 0 := by
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  simpa only [eq_comm] using coordinate_plane_null (0 : Fin d)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {g : BilinearField I M}

namespace SmoothMetric

open MetricCoordinates

variable (hg : SmoothMetric I g)

/-- The preferred charts with their actual metric weights. -/
def preferredChart (a : M) : DensityChart E M :=
  (preferred I a).weighted b hg

theorem preferred_cover : (⋃ a, (hg.preferredChart b a).target) = univ :=
  iUnion_eq_univ_iff.mpr fun p ↦ ⟨p, mem_extChartAt_source _⟩

/-- The parameter preimage of the geometric boundary is contained in the
boundary of the model, in every preferred chart. -/
theorem preferred_boundary_null (hI : volume (frontier (range I)) = 0) (a : M) :
    volume ((hg.preferredChart b a).patch (I.boundary M)) = 0 := by
  apply measure_mono_null _ hI
  intro y hy
  have hy' : y ∈ (extChartAt I a).target := hy.1
  let p := (extChartAt I a).symm y
  have hp : p ∈ (chartAt H a).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I a).map_target hy'
  have hb : I.IsBoundaryPoint p := hy.2
  have ht : extChartAt I a p ∈ frontier (extChartAt I a).target :=
    (ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas (I := I) one_ne_zero
      (chart_mem_atlas H a) hp).mp hb
  rw [show extChartAt I a p = y from (extChartAt I a).right_inv hy'] at ht
  refine ⟨subset_closure (extChartAt_target_subset_range a hy'), fun h ↦ ht.2 ?_⟩
  rw [extChartAt_target, interior_inter,
    ((chartAt H a).open_target.preimage I.continuous_symm).interior_eq]
  rw [extChartAt_target] at hy'
  exact ⟨hy'.1, h⟩

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Existence and uniqueness from the original atlas. The transition
law here holds even at boundary points with the within-chart derivative. -/
theorem existsUnique_volumeMeasure :
    ∃! μ : Measure M, ∀ a, μ.restrict (hg.preferredChart b a).target =
      (hg.preferredChart b a).localMeasure := by
  apply DensityChart.existsUnique_measure (hg.preferred_cover b) MeasurableSet.empty
  · intro a
    simp [DensityChart.patch]
  · exact fun a c ↦ weighted_compatible b (preferred I a) (preferred I c) hg ∅

/-- The geometric measure associated to this same metric. -/
def volumeMeasure : Measure M := (hg.existsUnique_volumeMeasure b).exists.choose

theorem volumeMeasure_preferred (a : M) :
    (hg.volumeMeasure b).restrict (hg.preferredChart b a).target =
      (hg.preferredChart b a).localMeasure :=
  (hg.existsUnique_volumeMeasure b).exists.choose_spec a

/-- The geometric volume has the prescribed values in every C¹ chart.
The chart need not have participated in the gluing. -/
theorem volumeMeasure_restrict (X : MetricCoordinates I M) :
    (hg.volumeMeasure b).restrict X.target = (X.weighted b hg).localMeasure := by
  let Y := X.weighted b hg
  apply measure_ext_of_open_cover (fun a ↦ (hg.preferredChart b a).target_open)
    (hg.preferred_cover b)
  intro a A hA ha
  have hAX := hA.inter X.target_open.measurableSet
  have hsub : A ∩ X.target ⊆ (hg.preferredChart b a).target := inter_subset_left.trans ha
  have hc : (hg.preferredChart b a).Compatible Y ∅ :=
    weighted_compatible b (preferred I a) X hg ∅
  rw [Measure.restrict_apply hA,
    DensityChart.measure_apply_of_restrict (hg.volumeMeasure_preferred b a) hAX hsub,
    hc.interior_patch hAX hsub inter_subset_right (by simp)]
  exact (Measure.restrict_apply hA (μ := Y.localMeasure) (s := X.target)).symm.trans
    (congrArg (fun μ : Measure M ↦ μ A) Y.restrict_localMeasure)

theorem volumeMeasure_properties :
    IsLocallyFiniteMeasure (hg.volumeMeasure b) ∧
    (∀ K, IsCompact K → hg.volumeMeasure b K < ∞) ∧ SigmaFinite (hg.volumeMeasure b) := by
  have hn : ∀ a, volume ((hg.preferredChart b a).patch ∅) = 0 := by
    intro a
    simp [DensityChart.patch]
  obtain ⟨hl, hk, hs, _⟩ := DensityChart.measure_properties (hg.preferred_cover b)
    MeasurableSet.empty hn (hg.volumeMeasure_preferred b)
  exact ⟨hl, hk, hs⟩

theorem volumeMeasure_boundary (hI : volume (frontier (range I)) = 0) :
    hg.volumeMeasure b (I.boundary M) = 0 :=
  (DensityChart.measure_properties (hg.preferred_cover b)
    (ModelWithCorners.isClosed_boundary (I := I) one_ne_zero).measurableSet
    (hg.preferred_boundary_null b hI) (hg.volumeMeasure_preferred b)).2.2.2

end SmoothMetric

end Curvature
