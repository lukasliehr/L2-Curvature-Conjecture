import Curvature.Measure.Coarea.FoliationChart.Interval
import Curvature.Measure.Coarea.FoliationChart.Bounds
import Curvature.Measure.Coarea.FoliationChart.Completed
import Curvature.Measure.Coarea.FoliationChart.Family
import Curvature.Measure.Coarea.FoliationChart.Block

/-!
# Coordinates adapted to a regular level

`st:coarea:foliation-chart` uses the ordinary smooth manifold model
of convention C1, with no boundary. The split chart below is an actual
coordinate map with values in the product of the normal and free spaces.
Its level charts are the coordinates of `SliceChart`, with tangent
directions identified in `AdaptedChart.slice_vectors`.

The imports also contain `st:xb-208:interval-order`,
`st:fd006-1:chart-volume` and `st:coarea:block`.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea.AdaptedChart

variable {V N E M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace V M] {U : Set M} {u : M → N}
    {split : V ≃L[ℝ] N × E} (A : AdaptedChart U u split)

theorem split_chart :
    let z := A.chart.trans split.toHomeomorph.toOpenPartialHomeomorph
    z.source = A.chart.source ∧
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,N × E) ∞ z z.source ∧
    ContMDiffOn 𝓘(ℝ,N × E) 𝓘(ℝ,V) ∞ z.symm z.target ∧
    (∀ x ∈ z.source, (z x).1 = u x) ∧
    ∀ c : N, (A.slice c).target = {y | (c,y) ∈ z.target} ∧
      z '' (z.source ∩ {x | x ∈ U ∧ u x = c}) = {c} ×ˢ (A.slice c).target := by
  intro z
  have he : z.source = A.chart.source := by
    ext x
    exact and_iff_left (mem_univ _)
  have ht (w : N × E) : w ∈ z.target ↔ split.symm w ∈ A.chart.target :=
    and_iff_right (mem_univ _)
  have hu (x) (hx : x ∈ z.source) : (z x).1 = u x := A.coordinates x (he.subset hx)
  refine ⟨he,split.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas A.smooth).mono he.subset),
    (contMDiffOn_symm_of_mem_maximalAtlas A.smooth).comp split.symm.contDiff.contMDiff.contMDiffOn
      (fun w hw => (ht w).mp hw),hu,fun c => ⟨?_,?_⟩⟩
  · exact Set.ext fun y => (ht (c,y)).symm
  ext w
  constructor
  · rintro ⟨x,⟨hx,hxc⟩,rfl⟩
    have hc : (z x).1 = c := (hu x hx).trans hxc.2
    refine ⟨hc,?_⟩
    change split.symm (c,(z x).2) ∈ A.chart.target
    rw [← hc, Prod.mk.eta]
    exact (ht _).mp (z.map_source hx)
  · rintro ⟨hc,hw⟩
    change w.1 = c at hc
    have hz : w ∈ z.target := by
      apply (ht _).mpr
      change split.symm (c,w.2) ∈ A.chart.target at hw
      rwa [← hc, Prod.mk.eta] at hw
    have hx := z.map_target hz
    refine ⟨z.symm w,⟨hx,A.subset (he.subset hx),?_⟩,z.right_inv hz⟩
    rw [← hu _ hx,z.right_inv hz]
    exact hc

end Curvature.Coarea.AdaptedChart
