import Curvature.Graph.Ordered.Solution
import Curvature.Graph.Ordered.Clock
import Curvature.Graph.Ordered.Trace
import Curvature.Graph.Heights

/-!
# Smooth spatial representatives of the unique ordered branch

All conclusions below concern the single branch selected by
the rectangle contraction, including the pointwise classical
trace in every working chart.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered
open Weighted.Elliptic (JacobiData)
open Weighted.Elliptic.JacobiData (potential)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open SmoothMap (rep)
open Rectangle (pair)
local notation "I" => 𝓘(ℝ,X)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

open scoped Curvature.WaveAtlas.Local Curvature.NormalFoliation
open Rectangle (width)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

namespace Solution
variable {A : Type u} {P : Input L A Λ M B}
    {p : Parameters Z} {O : Output Z P} {α : A} (s : Solution p O α)
open scoped Curvature.Graph.Ordered.Banach

theorem joint : ContMDiffOn A₄ R₁ ∞
    (fun z : ℝ × Y => z.1 + rep p.D p.range s.d (s.data.branch z.1) z.2)
    (Ioo (-(width (T Z/4) p.ρ₁ (p.C.{u,v} B))) (width (T Z/4) p.ρ₁ (p.C.{u,v} B)) ×ˢ univ) := by
  have hc := (Z.atlas P α).1
  let e := SmoothMap.equation O α p.D p.he p.hr p.range p.shift_pos s.d hc
  exact (e.heights hc (SmoothMap.U_open p.D p.range Z) isOpen_Ioo
    (SmoothMap.smooth O α p.D p.he p.hr p.range p.shift_pos s.d hc)
    s.data.continuous
    (fun _ ht => sub Z p.D p.range _ (s.data.branch_inside (abs_lt.mpr ht)))
    (fun _ ht => s.data.root (abs_lt.mpr ht))
    (fun _ ht => (s.data.invertible (abs_lt.mpr ht)).1)).2

theorem slice {t : ℝ} (ht : |t| < p.width.{u,v} B) :
    ContMDiff I R₁ ∞ (fun y => t + rep p.D p.range s.d (s.data.branch t) y) := by
  have hi : ContMDiff I A₄ ∞ (fun y : Y => (t,y)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  exact s.joint.comp_contMDiff hi (fun _ => ⟨abs_lt.mp (ht.trans_le (aG_width ..)),trivial⟩)

theorem trace {t : ℝ} (ht : |t| < p.width.{u,v} B) (i : Strip.Index Z) :
    EqOn (mean (Strip.metric O α i) (Strip.path O α i)
      (SmoothMap.height Z.selection p.D p.range s.d i (pair t (s.data.branch t)))) 0
      (Labels.working Z.selection i) :=
  trace_zero O α p.D p.he p.hr p.range p.shift_pos s.d (Z.atlas P α).1
    (sub Z p.D p.range _ (s.data.branch_inside_aG ht))
    (s.data.root (ht.trans_le (aG_width ..))) (s.slice ht) i

abbrev graph := height Z p.D p.range s.d s.data p.cJ

theorem clock :
    Clock.Ordered X s.graph ∧ Clock.Spacelike (O.collar α).d s.graph :=
  clock_branch O α p.D p.range s.d s.data s.regular p.margin.1 s.joint s.speed

end Solution
end Curvature.Graph.Ordered
