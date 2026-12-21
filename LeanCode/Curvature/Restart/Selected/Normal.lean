import Curvature.Restart.Selected.Product
import Curvature.Graph.Intrinsic.Recovery.Solution
import Curvature.Geometry.InclusionScaling

/-!
# The same normal and the same initial tensors

For Theorem 132.13 the two clocks are defined on different
open images of the same family. The unit normal is intrinsic
to the oriented graph. The zero graph is the original slice.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
open scoped Curvature.Weighted.Elliptic Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Restart.Selected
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

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false


theorem normal_eq (q : interval.{u,v} p B × Y) :
    normal A₄ (O.charts α).d.metric (ordered s).theta (graphMap (f s) q) =
      normal A₄ (O.charts α).d.metric s.clock.1.theta (graphMap (f s) q) := by
  let d := (O.charts α).d
  have H := Intrinsic.spacelike s.clock.1 d s.clock.2 (includeTime q.1)
  have G := Intrinsic.spacelike (ordered s) d (spacelike s) q.1
  exact H.normal_unique q.2 _ (G.unit q.2) (G.normal q.2) (G.future q.2)

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] in
private theorem constant_graph {J I : Opens ℝ} (g : J × Y → I)
    (h : Clock.Ordered X g) (d : NormalFoliation.Data (E := X) I Y)
    (hs : Clock.Spacelike d g) (t : J) (r : I) (he : ∀ y, g (t,y) = r) :
    inducedField S A₄ (Intrinsic.graph g t) d.metric = d.h r ∧
    Hypersurface.secondForm S A₄ d.smooth (Intrinsic.graph g t) (Intrinsic.N h d t) =
      d.second r := by
  have hj : Intrinsic.graph g t = (fun y => (r,y)) := funext fun y => Prod.ext (he y) rfl
  have hn : Intrinsic.N h d t = (fun y => d.T (Intrinsic.graph g t y)) := by
    funext y
    apply Eq.symm
    apply (Intrinsic.spacelike h d hs t).normal_unique y _ (d.unit _) _ (d.future _)
    intro w
    rw [hj]
    exact d.orthogonal r y w
  rw [hn,hj,d.leaf_metric,NormalFoliation.Data.second,dif_pos r.property]
  exact ⟨rfl,rfl⟩

variable (t : interval.{u,v} p B) (ht : t.val = 0)
include ht

theorem initial_fields :
    (Intrinsic.datum s (includeTime t)).g = P.g α ∧
      (Intrinsic.datum s (includeTime t)).k = P.k α := by
  let r₀ : Z.params.interval := ⟨0,by
    change 0 ∈ Ioo (-Z.c.a) Z.c.a
    exact ⟨neg_lt_zero.mpr Z.c.a_pos,Z.c.a_pos⟩⟩
  have he (y : Y) : s.graph (includeTime t,y) = r₀ := Subtype.ext (origin s t ht y)
  have hh := constant_graph s.graph s.clock.1 (O.charts α).d s.clock.2 (includeTime t) r₀ he
  rw [Intrinsic.datum_metric,Intrinsic.datum_second]
  exact ⟨hh.1.trans (O.charts α).initial_metric,hh.2.trans (O.charts α).initial_second⟩

theorem initial_metric : (Intrinsic.datum s (includeTime t)).g = P.g α :=
  (initial_fields s t ht).1

theorem initial_second : (Intrinsic.datum s (includeTime t)).k = P.k α :=
  (initial_fields s t ht).2

end Curvature.Restart.Selected
