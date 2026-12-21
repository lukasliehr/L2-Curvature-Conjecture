import Curvature.Restart.GraphSlab.Leaves
import Curvature.Restart.Assemble.Normal
import Curvature.Restart.Selected.Normal
import Curvature.Introduction.Development.Datum

/-!
# Normal trajectories with simultaneous bounds on every leaf

Theorem 132.13. Identify the first leaf before taking normal
trajectories. An isometry from the graph labels to each full
level supplies the estimates at all orders, on the same interval.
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
local notation "A₄" => 𝓡∂ 4
local notation "R₁" => 𝓘(ℝ,ℝ)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type u} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    {p : Parameters Z} {O : Output Z P} {α : ι} (s : Solution p O α)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open TimeCut (restricted)
open Temporal (inclusion ProductConclusion)
variable {b : ℝ} (hb : 0 < b) (hJ : Icc (0:ℝ) b ⊆ Selected.interval.{u,v} p B)

theorem leaves :
    let H := Selected.product s
    let C := cut H hb hJ
    letI := C.charts
    letI := C.manifold
    letI := sliceCharts H hb hJ
    letI := sliceManifold H hb hJ
    let G := C.metric (metric (O.charts α).d (Selected.f s))
    let T := restricted (clock (J := Selected.interval.{u,v} p B) (Y := Y)) (K hb)
    let e := leafIso H hb hJ ⟨0,(interval hb).zero⟩
    ∃ (F : ℝ × Y → Slab (Selected.interval.{u,v} p B) Y hb)
        (D : Development (P.datum α) A₄ (interval hb) G T (fun y => (e y).val) F),
      D.Smooth ∧ ProductConclusion A₄ G (K hb) T ⟨0,(interval hb).zero⟩
        (fun y => (e y).val) F ∧
      ∀ t : K hb, ∀ q : ℕ, lengthSup (D.datum t) + (D.datum t).P q ≤
        ENNReal.ofReal (Intrinsic.sizeCost Z B q) := by
  let H := Selected.product s
  let C := cut H hb hJ
  letI := C.charts
  letI := C.manifold
  letI := sliceCharts H hb hJ
  letI := sliceManifold H hb hJ
  let W := leaf_space H hb hJ
  let t₀ : K hb := ⟨0,(interval hb).zero⟩
  let e := leafIso H hb hJ t₀
  have hc := (cauchy H hb hJ).2.2.2.2
  obtain ⟨F,D,hd,hp⟩ := develop (D := P.datum α) (J := interval hb) W
    (closed_smooth_clock H hb hJ) (closed_vacuum H hb hJ)
    (fun t ht => hc ⟨t,ht⟩) (leaf_complete H hb hJ) (leaf_trace s hb hJ)
    (leaf_normalized s hb hJ) e
    ((selected_metric s hb hJ t₀).trans (Selected.initial_metric s (timestamp hJ t₀) rfl))
    ((selected_second s hb hJ t₀).trans (Selected.initial_second s (timestamp hJ t₀) rfl))
  refine ⟨F,D,hd,hp,?_⟩
  intro t q
  exact transfer_size s (Selected.includeTime (timestamp hJ t)) (D.datum t) (leafIso H hb hJ t)
    (selected_metric s hb hJ t) (selected_second s hb hJ t) q

end Curvature.Restart.GraphSlab
