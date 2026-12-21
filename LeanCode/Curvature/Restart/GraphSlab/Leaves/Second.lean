import Curvature.Restart.GraphSlab.Leaves.Map
import Curvature.Restart.GraphSlab.Leaves.Transport

/-!
# Second form of each full level in the original wave collar

The original normal is needed only on the open image of the
larger graph family. Compose the chart extension of the cut
inclusion with the graph map and use its full differential.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace Module
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart.GraphSlab
open Harmonic (X)
open Graph.Clock (graphMap)
open NormalFoliation (Data)
open Temporal (Leaf inclusion FlatChart)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}
variable {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

open TimeCut (Cut restricted restrict leafCharts)
local notation "A₄" => 𝓡∂ 4

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000

variable {b : ℝ} (hb : 0 < b) (hJ : Icc (0:ℝ) b ⊆ (J : Set ℝ))

variable {J' : Opens ℝ} {F : J' × Y → I} (ho : Graph.Clock.Ordered X F)
    (hs : Graph.Clock.Spacelike d F)

include hs in
omit [ConnectedSpace Y] [SecondCountableTopology Y] [T2Space Y] in
theorem normal_representative {p : I × Y} (hp : p ∈ Set.range (graphMap F)) :
    ∃ Z V, VectorRepresentative A (normal A d.metric ho.theta) p p Z V := by
  let c := chartAt (ℝ × X) p
  let U := c.target ∩ c.symm ⁻¹' Set.range (graphMap F)
  have hc : c ∈ maximalAtlas A ∞ (I × Y) := chart_mem_maximalAtlas p
  have hm : p ∈ c.source := mem_chart_source _ _
  refine ⟨_,U,c.isOpen_inter_preimage_symm ho.local_diffeo.isOpen_range,
    ⟨c.map_source hm,?_⟩,Graph.Intrinsic.normal_coordinates ho d hs hc,?_⟩
  · change c.symm (c p) ∈ Set.range (graphMap F)
    rwa [c.left_inv hm]
  intro y hy
  obtain ⟨z,hz,rfl⟩ := c.surjOn hy.2.1
  have hz' : z ∈ (extChartAt A p).source := by rwa [extChartAt_source]
  change Atlas.vectorCoords c _ (c z) = vectorEntry A p _ (extChartAt A p z)
  rw [Atlas.vectorCoords_apply hc hz,vectorEntry_apply hz']
  rfl

include hs in
theorem leaf_second (hm : ∀ q, graphMap f q ∈ Set.range (graphMap F))
    (hn : ∀ q, normal A d.metric h.ordered.theta (graphMap f q) =
      normal A d.metric ho.theta (graphMap f q)) (t : K hb) :
    let P := cut h hb hJ
    letI := P.charts
    letI := P.manifold
    letI := sliceCharts h hb hJ
    letI := sliceManifold h hb hJ
    let j := fun y => (f (timestamp hJ t,y),y)
    inducedField S S (leafIso h hb hJ t) ((leaf_space h hb hJ).spacelike t).k =
      Hypersurface.secondForm S A d.smooth j (fun y => normal A d.metric ho.theta (j y)) := by
  let P := cut h hb hJ
  letI := P.charts
  letI := P.manifold
  letI := sliceCharts h hb hJ
  letI := sliceManifold h hb hJ
  have hi (z : Slab J Y hb) (u v : TangentSpace A₄ z) :
      P.metric (metric d f) z u v = d.metric (point f hb z)
        (mfderiv A₄ A (point f hb) z u) (mfderiv A₄ A (point f hb) z v) := by
    rw [show P.metric (metric d f) = _ from induced h hb hJ]
    rfl
  exact pull_second (leaf_space h hb hJ) (closed_smooth_clock h hb hJ)
    d.smooth ((point_smooth h hb hJ).mdifferentiable (by simp))
    (point_charts h hb hJ) (by simp [finrank_prod]) hi
    (fun z => normal_representative ho hs (hm z.val))
    (fun z => (closed_normal h hb hJ z).trans (hn z.val)) t (leafIso h hb hJ t)

end Curvature.Restart.GraphSlab
