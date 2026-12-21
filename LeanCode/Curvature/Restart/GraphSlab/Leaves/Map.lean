import Curvature.Restart.GraphSlab.Vacuum
import Curvature.Geometry.TimeCut.LeafGeometry
import Curvature.Geometry.IsometricPullbacks.Distance
import Curvature.Restart.GraphBounds.Lapse

/-!
# The original labels of every closed graph fibre

For `st:a15-common:development`, use the spatial label
diffeomorphism in the open product, then insert the membership
proof for the restricted slab. Both endpoints use these maps.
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

abbrev K {b : ℝ} (hb : 0 < b) := (interval hb).toDomain
abbrev Slice (J : Opens ℝ) (Y : Type*) {b : ℝ} (hb : 0 < b) (t : K hb) :=
  Leaf (K hb) (restricted (clock (J := J) (Y := Y)) (K hb)) t

def timestamp {J : Opens ℝ} {b : ℝ} {hb : 0 < b}
    (hJ : Icc (0:ℝ) b ⊆ (J : Set ℝ)) (t : K hb) : J := ⟨t.val,hJ t.property⟩

@[implicit_reducible] def sliceCharts (h : GraphProduct g₀ d f a C l U) (hb : 0 < b)
    (hJ : Icc (0:ℝ) b ⊆ (J : Set ℝ)) :
    ∀ t : K hb, ChartedSpace X (Slice J Y hb t) :=
  letI := charts h
  let sub : (K hb).carrier ⊆ (domain h).carrier := hJ
  leafCharts (t := clock (J := J) (Y := Y)) sub

theorem sliceManifold : letI := sliceCharts h hb hJ
    ∀ t : K hb, IsManifold S ∞ (Slice J Y hb t) := by
  letI := charts h
  letI := leafManifold h
  have sub : (K hb).carrier ⊆ (domain h).carrier := hJ
  exact TimeCut.leafManifold (t := clock (J := J) (Y := Y)) sub

def leafIso (h : GraphProduct g₀ d f a C l U) (hb : 0 < b)
    (hJ : Icc (0:ℝ) b ⊆ (J : Set ℝ)) (t : K hb) : letI := sliceCharts h hb hJ
    Diffeomorph S S Y (Slice J Y hb t) ∞ :=
  letI := charts h
  letI := leafManifold h
  let sub : (K hb).carrier ⊆ (domain h).carrier := hJ
  letI := leafCharts (t := clock (J := J) (Y := Y)) sub
  (identify h ((K hb).inclusion sub t)).trans (TimeCut.leafDiffeomorph sub t).symm

theorem leafIso_apply (t : K hb) (x : Y) :
    (leafIso h hb hJ t x).val.val = (timestamp hJ t,x) := rfl

theorem leafIso_point (t : K hb) (x : Y) :
    point f hb (leafIso h hb hJ t x).val = (f (timestamp hJ t,x),x) := rfl

theorem leaf_space :
    let P := cut h hb hJ
    letI := P.charts
    letI := sliceCharts h hb hJ
    Temporal.Space A₄ (P.metric (metric d f)) (K hb) (restricted clock (K hb)) := by
  letI := charts h
  letI := leafManifold h
  have sub : (K hb).carrier ⊆ (domain h).carrier := hJ
  exact (cut h hb hJ).temporalSpace (space h) sub

theorem point_charts :
    letI := (cut h hb hJ).charts
    HasChartExtensions A₄ A (point f hb) :=
  letI := (cut h hb hJ).charts
  (chartExtensions_of_smooth h.ordered.graph_smooth).comp (cut h hb hJ).extensions

theorem leaf_metric (t : K hb) :
    let P := cut h hb hJ
    letI := P.charts
    letI := sliceCharts h hb hJ
    inducedField S S (leafIso h hb hJ t)
      (inducedField S A₄ (inclusion (K hb) (restricted clock (K hb)) t)
        (P.metric (metric d f))) =
      GraphProduct.γ d f (timestamp hJ t) := by
  let P := cut h hb hJ
  letI := P.charts
  letI := P.manifold
  letI := sliceCharts h hb hJ
  letI := sliceManifold h hb hJ
  let j := inclusion (K hb) (restricted (clock (J := J) (Y := Y)) (K hb)) t
  let e := leafIso h hb hJ t
  intro Q
  funext x
  have hi := ((leaf_space h hb hJ).slab.smooth t).mdifferentiable (by simp) (e x)
  have he' := e.mdifferentiable (by simp) x
  have hg := (point_smooth h hb hJ).mdifferentiable (by simp) (j (e x))
  have hd (v : TangentSpace S x) :
      mfderiv S A (fun x => (f (timestamp hJ t,x),x)) x v =
        mfderiv A₄ A (point f hb) (j (e x)) (mfderiv S A₄ j (e x) (mfderiv S S e x v)) :=
    (mfderiv_comp_apply (f := j ∘ e) x hg (hi.comp x he') v).trans
      (congrArg (mfderiv A₄ A (point f hb) (j (e x))) (mfderiv_comp_apply x hi he' v))
  ext u v
  erw [show Q.metric (metric d f) = _ from induced h hb hJ,GraphProduct.γ,
    inducedField_apply,inducedField_apply,inducedField_apply,inducedField_apply,hd,hd]
  rfl

theorem leaf_complete (t : K hb) :
    let P := cut h hb hJ
    letI := P.charts
    letI := P.manifold
    letI := sliceCharts h hb hJ
    letI := sliceManifold h hb hJ
    ((leaf_space h hb hJ).slab.slice_metric t).LengthComplete := by
  let P := cut h hb hJ
  letI := P.charts
  letI := P.manifold
  letI := sliceCharts h hb hJ
  letI := sliceManifold h hb hJ
  exact (IsometricPullback.complete_iff (leafIso h hb hJ t)
    (h.riemannian (timestamp hJ t)) ((leaf_space h hb hJ).slab.slice_metric t)
    (leaf_metric h hb hJ t)).mp (h.complete_slice _)

end Curvature.Restart.GraphSlab
