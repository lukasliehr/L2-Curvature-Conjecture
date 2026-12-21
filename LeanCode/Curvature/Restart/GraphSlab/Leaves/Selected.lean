import Curvature.Restart.GraphSlab.Leaves.Second
import Curvature.Restart.Selected.Normal
import Curvature.Restart.Selected
import Curvature.Graph.Intrinsic.Recovery

/-!
# The chosen graph on the closed slab

Every restricted level corresponds to the original graph at the
same real parameter. Keep its original future normal for both
the second form and the data used in the intrinsic estimate.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
open scoped Curvature.Weighted.Elliptic Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Restart.GraphSlab
open Graph
open Graph.Ordered (Parameters Solution)
open Graph.SmoothMap (rep)
open Graph.Clock (graphMap)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "R₁" => 𝓘(ℝ,ℝ)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type u} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    {p : Parameters Z} {O : Output Z P} {α : ι} (s : Solution p O α)
    {b₀ : ℝ} (hb : 0 < b₀) (hJ : Icc (0:ℝ) b₀ ⊆ Selected.interval.{u,v} p B)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open Graph.Intrinsic (datum)
open Temporal (inclusion)
open TimeCut (restricted)
local notation "R₄" => 𝓡∂ 4
local notation "H" => Selected.product s

theorem selected_metric (t : K hb) :
    let P := cut H hb hJ
    letI := P.charts
    letI := sliceCharts H hb hJ
    inducedField S S (leafIso H hb hJ t)
      (inducedField S R₄ (inclusion (K hb) (restricted clock (K hb)) t)
        (P.metric (metric (O.charts α).d (Selected.f s)))) =
      (datum s (Selected.includeTime (timestamp hJ t))).g :=
  leaf_metric H hb hJ t

theorem selected_second (t : K hb) :
    let P := cut H hb hJ
    letI := P.charts
    letI := P.manifold
    letI := sliceCharts H hb hJ
    letI := sliceManifold H hb hJ
    inducedField S S (leafIso H hb hJ t) ((leaf_space H hb hJ).spacelike t).k =
      (datum s (Selected.includeTime (timestamp hJ t))).k :=
  leaf_second H hb hJ s.clock.1 s.clock.2
    (fun q => ⟨(Selected.includeTime q.1,q.2),rfl⟩) (Selected.normal_eq s) t

theorem leaf_trace (t : K hb) :
    let P := cut H hb hJ
    letI := P.charts
    letI := P.manifold
    letI := sliceCharts H hb hJ
    letI := sliceManifold H hb hJ
    let W := leaf_space H hb hJ
    ∀ q, Initial.trace (W.slab.slice_metric t) (W.spacelike t).k q = 0 := by
  let P := cut H hb hJ
  letI := P.charts
  letI := P.manifold
  letI := sliceCharts H hb hJ
  letI := sliceManifold H hb hJ
  let W := leaf_space H hb hJ
  let D := datum s (Selected.includeTime (timestamp hJ t))
  let e := leafIso H hb hJ t
  intro _ _ q
  obtain ⟨y,rfl⟩ := e.surjective q
  exact (Initial.trace_pullback e D.metric (W.slab.slice_metric t)
    (selected_metric s hb hJ t).symm (selected_second s hb hJ t).symm y).symm.trans
      (D.constraints y).1

theorem leaf_normalized (t : K hb) :
    let P := cut H hb hJ
    letI := P.charts
    let G := P.metric (metric (O.charts α).d (Selected.f s))
    let T := restricted (clock (J := Selected.interval.{u,v} p B) (Y := Y)) (K hb)
    ∀ ε : ℝ, 0 < ε → ∃ A : Set (Slice (Selected.interval.{u,v} p B) Y hb t), IsCompact A ∧
      ∀ q ∉ A, |lapse R₄ G T q.val - 1| < ε := by
  let P := cut H hb hJ
  letI := P.charts
  letI := sliceCharts H hb hJ
  let e := leafIso H hb hJ t
  intro _ G T ε hε
  obtain ⟨L,hL,h⟩ := (Green.cocompact_iff _ _).mp
    (Selected.normalized s (timestamp hJ t)) ε hε
  refine ⟨e '' L,hL.image e.continuous,fun q hq => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective q
  have hn : y ∉ L := fun hy => hq ⟨y,hy,rfl⟩
  have hh : lapse R₄ G T (e y).val =
      Selected.n s (graphMap (Selected.f s) (timestamp hJ t,y)) :=
    closed_lapse H hb hJ (e y).val
  exact (congrArg (fun z : ℝ => |z-1|) hh).trans_lt (h y hn)

end Curvature.Restart.GraphSlab
