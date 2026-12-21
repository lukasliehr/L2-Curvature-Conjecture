import Curvature.Graph.Intrinsic.Bounds.Height
import Curvature.Graph.Intrinsic.Bounds.Smooth
import Curvature.Graph.Intrinsic.Bounds.Ambient

/-!
# Coordinate bounds before the choice of a graph

The estimates of `st:a15-induced:persistence` hold for the
entire ordered rectangle, for every smooth height represented
there. The component norms use the unweighted label measure.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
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

theorem coordinate_bounds (d : p.D.Member (P.metric α) (P.k α))
    {t : ℝ} {w : p.D.core.XSpace p.σ}
    (hz : pair t w ∈ Rectangle.openSet _ (Ordered.T Z/4) p.ρ₁)
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun y => t + rep p.D p.range d w y)) (j : ℕ) :
    let f := height Z.selection p.D p.range d i (pair t w)
    let μ := (patch Z.selection i).μ
    eLpNorm (second O α i f) 2 μ ≤ secondCost p B ∧
    eLpNorm (ambient O α i f j) 2 μ ≤ ambientCost Z B j ∧
    ContDiffOn ℝ ∞ (second O α i f) (working Z.selection i) ∧
    ContDiffOn ℝ ∞ (ambient O α i f j) (working Z.selection i) := by
  intro f μ
  have hh : ContDiffOn ℝ ∞ f (working Z.selection i) :=
    (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (Labels.label_atlas Z.selection i)))).mono
      (Labels.working_target Z.selection i)
  have he (x) (hx : x ∈ working Z.selection i) :=
    Ordered.first_jet Z p.D p.range d (Z.atlas P α).1 hz i (Labels.working_sub Z.selection i hx)
  have ht (x) (hx : x ∈ working Z.selection i) : f x ∈ Strip.times Z := (he x hx).1
  have hp (x) (hx : x ∈ working Z.selection i) :
      ‖fderiv ℝ f x‖ ≤ FirstJets.slope Z.c.C Z.c.a := (he x hx).2.2.2.le
  exact ⟨second_on_rectangle p O α i d hz
      (hh.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),
    ambient_bound O α i ht j,second_smooth O α i hh ht hp,ambient_smooth O α i hh ht j⟩

end Curvature.Graph.Intrinsic
