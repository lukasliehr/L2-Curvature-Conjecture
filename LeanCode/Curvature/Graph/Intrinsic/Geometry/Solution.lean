import Curvature.Graph.Intrinsic.Geometry
import Curvature.Graph.Intrinsic.Embedding.Normal
import Curvature.Graph.Ordered.Construction

/-!
# Uniform geometry along the ordered solution

Project the common rectangle estimates onto the actual branch at
each time of the embedded graph family. The reference volume scale
uses no derivative cap beyond the original collar data.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.NormalFoliation
open scoped Curvature.Weighted.Elliptic Curvature.WaveAtlas.Local
open scoped Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Graph.Ordered.Solution
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open FirstJets (gramBound)
local notation "I" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {A : Type u} {P : Input L A Λ M B}
    {p : Parameters Z} {O : Output Z P} {α : A} (s : Solution p O α)
    (t : graphInterval (T Z/4) p.ρ₁ (p.C.{u,v} B) p.cJ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

theorem height_time (y : Y) : (s.graph (t,y)).val ∈ Strip.times Z :=
  in_strip Z p.D p.range s.d (s.data.branch_inside_aG (abs_lt_aG t)) y

theorem height_slope (i : Strip.Index Z) {x : X} (hx : x ∈ Labels.extended Z.selection i) :
    ‖fderiv ℝ (Intrinsic.read s.graph t (Labels.label Z.selection i)) x‖ ≤
      FirstJets.slope Z.c.C Z.c.a :=
  (first_jet Z p.D p.range s.d (Z.atlas P α).1
    (s.data.branch_inside_aG (abs_lt_aG t)) i hx).2.2.2.le

theorem label_control :
    Intrinsic.Geometry.Control Z.selection
      (inducedField I A₄ (Intrinsic.graph s.graph t) (O.collar α).d.metric)
      (gramBound Z.c.C Z.c.a) :=
  Intrinsic.Geometry.control O α s.clock.1 t (s.height_time t) (fun i _ => s.height_slope t i)

theorem uniform_geometry :
    let h := (Intrinsic.spacelike s.clock.1 (O.collar α).d s.clock.2 t).spatial
    h.LengthComplete ∧ Nonempty h.CutoffSequence ∧
      ENNReal.ofReal (Intrinsic.Geometry.lower r (gramBound Z.c.C Z.c.a)) ≤ volumeRadius h 1 :=
  Intrinsic.Geometry.uniform O α s.clock.1 t (s.height_time t)
    (fun i _ => s.height_slope t i) (Intrinsic.spacelike s.clock.1 (O.collar α).d s.clock.2 t).spatial

end Curvature.Graph.Ordered.Solution
