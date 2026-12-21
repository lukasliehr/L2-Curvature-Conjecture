import Curvature.Bel.Region
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Compact initial graph integral

For `st:fd021-1:comparison-balance`, restrict the pushed-forward
induced metric volume to the initial comparison face. No compactness
of the full graph is needed.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

theorem integrable_compact_of_measure {V : Type*} [TopologicalSpace V] [T2Space V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V} {K : Set V}
    (hk : IsCompact K) (hm : μ K < ⊤) {f : V → ℝ} (hf : ContinuousOn f K) :
    IntegrableOn f K μ := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf
  exact IntegrableOn.of_bound hm (hf.aestronglyMeasurable hk.measurableSet)
    B ((ae_restrict_mem hk.measurableSet).mono hB)

namespace Region
variable (R : Region) {P : ChartPoint → ChartPoint →L[ℝ] ℝ}

theorem graph_finite : R.graph.measure R.initial < ⊤ := by
  have hc : IsCompact ((Subtype.val : R.graph.points → ChartPoint) ⁻¹' R.initial) :=
    Subtype.isCompact_iff.mpr (by rw [image_preimage_eq_of_subset
      (by rw [Subtype.range_coe]; exact R.initial_subset)]; exact R.initial_compact)
  rw [Graph.measure,Measure.map_apply measurable_subtype_coe R.initial_compact.measurableSet]
  exact (R.graph.spacelike.toSmoothMetric.volumeMeasure_properties
    (EuclideanSpace.basisFun (Fin 3) ℝ)).2.1 _ hc

theorem initial_finite : IsFiniteMeasure R.initialMeasure :=
  ⟨by rw [initialMeasure,Measure.restrict_apply_univ]; exact R.graph_finite⟩

theorem T₀_continuous : ContinuousOn R.T₀ R.initial :=
  (continuousOn_iff_continuous_restrict.mpr
    R.graph.normal_smooth.continuous).mono R.initial_subset

theorem initial_integrable (hP : ChartSmooth R.O P) :
    Integrable (fun p => P p (R.T₀ p)) R.initialMeasure := by
  have hsub : R.initial ⊆ R.O := fun _ h => h.1.1
  exact integrable_compact_of_measure R.initial_compact R.graph_finite
    ((hP.smoothOn.continuousOn.mono hsub).clm_apply R.T₀_continuous)

end Region
end Curvature.Bel
