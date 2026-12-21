import Curvature.Green.LogLapse.Chart.Domain

/-!
# Smooth zero extensions across the edge of a chart

For `st:global-maximal:lapse-W2`, a compactly supported profile on
one side of the chart pulls back to a compact smooth function on
the other side, provided its support stays in the chart. This
applies to the radial cutoffs and to all compact tests on the
restricted coordinate domain.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace X N] [T2Space M]

theorem extend_chart (χ : OpenPartialHomeomorph M N)
    (hχ : ContMDiffOn I I ∞ χ χ.source) {u : N → ℝ}
    (hu : ContMDiff I R ∞ u) (hk : HasCompactSupport u) (hs : tsupport u ⊆ χ.target) :
    let b := χ.source.indicator (u ∘ χ)
    ContMDiff I R ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ χ.symm '' tsupport u := by
  intro b
  have hc : IsCompact (χ.symm '' tsupport u) :=
    hk.image_of_continuousOn (χ.symm.continuousOn.mono hs)
  have ht : tsupport b ⊆ χ.symm '' tsupport u := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_cases h : x ∈ χ.source
    · have hm : χ x ∈ Function.support u := by
        change χ.source.indicator (u ∘ χ) x ≠ 0 at hx
        rw [indicator_of_mem h] at hx
        exact hx
      exact ⟨χ x,subset_tsupport _ hm,χ.left_inv h⟩
    · exact (hx (indicator_of_notMem h _)).elim
  refine ⟨fun x => ?_,hc.of_isClosed_subset (isClosed_tsupport _) ht,ht⟩
  by_cases hx : x ∈ χ.source
  · apply ((hu _).comp x (hχ.contMDiffAt (χ.open_source.mem_nhds hx))).congr_of_eventuallyEq
    filter_upwards [χ.open_source.mem_nhds hx] with y hy using indicator_of_mem hy _
  · have hn : x ∉ tsupport b := fun h =>
      hx ((show χ.symm '' tsupport u ⊆ χ.source from image_subset_iff.mpr
        fun _ hz => χ.map_target (hs hz)) (ht h))
    exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

end Curvature.Green.LogLapse
