import Curvature.Graph.Intrinsic.Bounds.Rectangle
import Curvature.Graph.Ordered.Construction

/-!
# Coordinate bounds on the ordered branch

Step 1 of `st:a15-induced:persistence`. The branch, chart
height and frame of derivatives are all those of the chosen
collar. The bounds hold on the entire larger time interval
of the smooth branch and in particular on its clock interval.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
open scoped Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Graph.Intrinsic
open Sobolev (axis)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (metric matrix path maximum)
open Labels (patch working extended)
open Ordered (Parameters)
open SmoothMap (height rep)
open Rectangle (pair)
local notation "I" => 𝓘(ℝ,X)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type u} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    (p : Parameters Z) (O : Output Z P) (α : ι) (i : Strip.Index Z)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

theorem bounds {p : Parameters Z} {O : Output Z P} {α : ι}
    (s : Ordered.Solution p O α) {t : ℝ} (ht : |t| < p.width.{u,v} B)
    (i : Strip.Index Z) (j : ℕ) :
    let f := height Z.selection p.D p.range s.d i (pair t (s.data.branch t))
    let μ := (patch Z.selection i).μ
    eLpNorm (second O α i f) 2 μ ≤ secondCost p B ∧
    eLpNorm (ambient O α i f j) 2 μ ≤ ambientCost Z B j ∧
    ContDiffOn ℝ ∞ (second O α i f) (working Z.selection i) ∧
    ContDiffOn ℝ ∞ (ambient O α i f j) (working Z.selection i) :=
  coordinate_bounds p O α i s.d (s.data.branch_inside_aG ht) (s.slice ht) j

end Curvature.Graph.Intrinsic
