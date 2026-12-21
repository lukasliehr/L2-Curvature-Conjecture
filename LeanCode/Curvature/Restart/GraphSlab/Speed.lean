import Curvature.Restart.GraphSlab.Open.Basic
import Curvature.Restart.GraphBounds
import Curvature.Restart.GraphSlab.Cut

/-!
# Uniform causal speed in the original labels

For Lemma 134.15 use the projection to the unchanged spatial
coordinate of the open graph product. The differential carries
the normal cone to that of the geometric graph clock.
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


omit [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y] in
theorem projection_smooth :
    ContMDiff A S ∞ (Prod.snd : J × Y → Y) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

omit [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y] in
theorem projection_deriv (q : J × Y) (v : TangentSpace A q) :
    mfderiv A S Prod.snd q v = (v : ℝ × X).2 := by
  erw [modelWithCornersSelf_prod,mfderiv_snd (I := R) (I' := S)]
  rfl

include h
theorem bounded_speed (hm : SmoothMetric A (metric d f))
    (ht : ∀ q : J × Y, clockSquare A (metric d f) clock q < 0) :
    Causal.SpeedBound A (metric d f) clock g₀ Prod.snd (GraphProduct.V₀ a C U) := by
  intro q v hv
  let L := mfderiv A A (graphMap f) q
  have he : mvfderiv A h.ordered.theta (graphMap f q) (L v) = mvfderiv A clock q v :=
    (h.ordered.theta_derivative q v).trans (Coarea.ZeroShift.clock_deriv q v).symm
  have hp := hv.clock_pos hm (ht q)
  have hc : Causal.Future A d.metric (normal A d.metric h.ordered.theta) (graphMap f q) (L v) := by
    refine ⟨?_,hv.causal,(h.directed q (L v)).mpr (he.symm ▸ hp)⟩
    intro hz
    rw [hz,map_zero] at he
    exact hp.ne he
  have hu := (h.causal_speed q (L v) hc).2.2
  have h₂ : (L v : ℝ × X).2 = (v : ℝ × X).2 := by
    have hu := congrArg (fun z : TangentSpace A (graphMap f q) => (z : ℝ × X).2)
      (h.ordered.derivative q v)
    exact hu
  dsimp only at hu ⊢
  rw [projection_deriv]
  rw [he,h₂] at hu
  exact hu

end Curvature.Restart.GraphSlab
