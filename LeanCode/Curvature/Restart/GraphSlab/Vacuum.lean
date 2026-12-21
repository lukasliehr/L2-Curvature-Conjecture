import Curvature.Restart.GraphSlab
import Curvature.Restart.GraphSlab.Open.Vacuum
import Curvature.Geometry.TimeCut.Transport

/-!
# Vacuum and lapse on the chosen closed graph slab

Use the pullback of the wave metric all the way to each cap.
The time normal stays in the original time orientation.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart.GraphSlab
open Harmonic (X)
open NormalFoliation (Data)
open Graph
open Graph.Clock (speed slope graphMap spatialGradient)
local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "A" => 𝓘(ℝ,ℝ × X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}
    {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

open TimeCut (Cut restricted restrict leafCharts)
local notation "A₄" => 𝓡∂ 4

variable {b : ℝ} (hb : 0 < b) (hJ : Icc (0:ℝ) b ⊆ (J : Set ℝ))

theorem closed_vacuum :
    let P := cut h hb hJ
    letI := P.charts
    letI := P.manifold
    (P.metric_smooth (lorentzian h)).Vacuum := by
  let P := cut h hb hJ
  letI := P.charts
  letI := P.manifold
  have hh := P.vacuum (lorentzian h) (fun p _ => vacuum h p)
  exact fun p => hh p (mem_univ p)

theorem closed_smooth_clock :
    let P := cut h hb hJ
    letI := P.charts
    SmoothScalar A₄ (restricted (clock (J := J) (Y := Y)) (interval hb).toDomain) :=
  (cut h hb hJ).smooth_clock Coarea.ZeroShift.smooth_clock

theorem closed_lapse (z : Slab J Y hb) :
    let P := cut h hb hJ
    letI := P.charts
    Curvature.lapse A₄ (P.metric (metric d f)) (restricted clock (interval hb).toDomain) z =
      Curvature.lapse A d.metric h.ordered.theta (point f hb z) := by
  letI := charts h
  exact ((cut h hb hJ).lapse (lorentzian h) (space h).slab.clock z).trans (lapse_eq h z.val)

theorem closed_normal (z : Slab J Y hb) :
    let P := cut h hb hJ
    letI := P.charts
    mfderiv A₄ A (point f hb) z
      (normal A₄ (P.metric (metric d f)) (restricted clock (interval hb).toDomain) z) =
        normal A d.metric h.ordered.theta (point f hb z) := by
  letI := charts h
  let P := cut h hb hJ
  letI := P.charts
  letI := P.manifold
  have he : mfderiv A₄ A (point f hb) z =
      (mfderiv A A (graphMap f) z.val).comp (mfderiv A₄ A Subtype.val z) :=
    mfderiv_comp z (h.ordered.graph_smooth.mdifferentiable (by simp) z.val)
      (P.smooth.mdifferentiable (by simp) z)
  refine (DFunLike.congr_fun he _).trans ?_
  exact (congrArg (mfderiv A A (graphMap f) z.val)
    (P.normal (lorentzian h) (space h).slab.clock z)).trans (normal_map h z.val)

end Curvature.Restart.GraphSlab
