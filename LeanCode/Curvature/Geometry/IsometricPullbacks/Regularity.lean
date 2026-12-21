import Curvature.Geometry.IsometricPullbacks.Derivative

/-!
# Smooth fields in the two atlas conventions

On a boundaryless manifold the chart-transition germs are already
defined on open model subsets. Thus the local extension convention
used for intrinsic sizes implies regularity in every maximal-atlas
chart, with the same basis.

See `st:fm208-1:isometric-pullbacks`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsometricPullback

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {χ ξ : OpenPartialHomeomorph M E} {p : M}
local notation "I" => 𝓘(ℝ,E)

private def change (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M)
    (hp : p ∈ χ.source) (hp' : p ∈ ξ.source) : Cap.Change I χ ξ p where
  domain := χ.target ∩ χ.symm ⁻¹' ξ.source
  f := ξ ∘ χ.symm
  open_domain := χ.isOpen_inter_preimage_symm ξ.open_source
  mem := ⟨χ.map_source hp,by change χ.symm (χ p) ∈ ξ.source; rwa [χ.left_inv hp]⟩
  smooth := contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hξ).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left) inter_subset_right)
  mapsTo q hq h := by
    have hh : χ.symm (χ q) ∈ ξ.source := h.2
    rwa [χ.left_inv hq] at hh
  agrees q hq _ := congrArg ξ (χ.left_inv hq)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

private def smoothChart (hχ : χ ∈ maximalAtlas I ∞ M) : Cap.SmoothChart I M where
  chart := χ
  member := hχ
  fromCenter p hp := ⟨change (chart_mem_maximalAtlas p) hχ (mem_chart_source _ _) hp⟩
  toCenter p hp := ⟨change hχ (chart_mem_maximalAtlas p) hp (mem_chart_source _ _)⟩

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    {r s : ℕ} {A : Tensor.Field E M r s}

theorem regular_of_coarea (hA : Coarea.RegularTensor I b ∞ A) :
    Tensor.RegularOn b ∞ A univ := by
  intro χ hχ i j
  rw [preimage_univ,inter_univ]
  apply χ.open_target.contDiffOn_iff.mpr
  intro y hy
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
  let c := smoothChart hχ
  have ha : HasChartExtensions I I (id : M → M) := chartExtensions_of_smooth contMDiff_id
  obtain ⟨U,B,ho,hm,hb,he⟩ := Cap.array_extension b A c ha hA hp
  refine ((hb i j).contDiffAt (ho.mem_nhds hm)).congr_of_eventuallyEq ?_
  filter_upwards [χ.open_target.mem_nhds (χ.map_source hp),ho.mem_nhds hm] with x hx hx'
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hx
  have he' := he ⟨(c.chart.extend I).map_source (show q ∈ (c.chart.extend I).source by
    rw [c.chart.extend_source]; exact hq),hx'⟩
  have hi : c.basis ha hq b = Atlas.coordinateBasis hχ hq b := by
    ext1 k
    apply (Atlas.differential hχ hq).injective
    rw [Atlas.coordinateBasis_apply,ContinuousLinearEquiv.apply_symm_apply]
    exact c.D_basis ha hq b k
  change Tensor.inChart b χ A i j (χ q) = B (c.chart.extend I q) i j
  rw [he',Cap.entries_apply b A c ha hq,hi,Tensor.inChart_apply b hχ hq]

end Curvature.IsometricPullback
