import Curvature.Graph.Intrinsic.Integration.Observer
import Curvature.Graph.Intrinsic.Integration.Measure
import Curvature.DivCurl.LeafRecovery

/-!
# Completed geometric norms from the spatial cover

For `st:a15-induced:persistence`, integrate on the original
Borel volume of the induced metric and pass to completion using
continuity of both fibre lengths.
-/

open MeasureTheory
open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X)
open NormalFoliation (Data)
open NormalFoliation.Data (timeField)

local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "b₀" => Initial.basis
local notation "R₁" => 𝓘(ℝ,ℝ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {n : ℕ} {L : WaveAtlas.Layout Y r R n}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B}
    {Z : WaveAtlas.Construction.Plan L Λ M}
    (O : WaveAtlas.Construction.Output Z P) (α : A)
    {J : Opens ℝ} {f : J × Y → Z.params.interval} (h : Clock.Ordered X f)
    (hs : Clock.Spacelike (O.collar α).d f) (s : J)

    (ht : ∀ y, (f (s,y)).val ∈ Strip.times Z)
    (hp : ∀ i, ∀ x ∈ Labels.extended Z.selection i,
      ‖fderiv ℝ (Intrinsic.read f s (Labels.label Z.selection i)) x‖ ≤ FirstJets.slope Z.c.C Z.c.a)
    (H : DivCurl.MaximalVacuum (E := X) (O.collar α).d.metric (graph f s)
      (N h (O.collar α).d s) (O.collar α).d.orientation)

open Labels (label working extended available)
open Strip (metric path)
open Sobolev (axis)
open scoped Matrix.Norms.Frobenius

local notation "o₀" => EuclideanSpace.basisFun (Fin 3) ℝ

include hs ht hp

theorem k_integral {C : ℝ≥0∞}
    (hk : ∀ i, eLpNorm (second O α i (Intrinsic.read f s (label Z.selection i))) 2
      (Labels.patch Z.selection i).μ ≤ C) :
    H.spatial.tensorLp o₀ 2 univ H.kTensor ≤
      transferCost Z.selection (FirstJets.gramBound Z.c.C Z.c.a) (spatialFactor Z) C := by
  rw [IsRiemannian.tensorLp,IsRiemannian.scalarLp_univ]
  refine Eq.trans_le (eLpNorm_completion_eq (μ := Harmonic.volumeMeasure H.spatial)
    H.continuous_kLength.aestronglyMeasurable 2) ?_
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  exact transfer Z.selection H.spatial (Geometry.one_le_gram Z)
    (Geometry.control O α h s ht hp) _ H.continuous_kLength
    (fun i => second O α i (Intrinsic.read f s (label Z.selection i)))
    (kLength_bound O α h hs s ht hp H) hk

theorem W_integral (j : ℕ) {C : ℝ≥0∞}
    (hw : ∀ i, eLpNorm (ambient O α i (Intrinsic.read f s (label Z.selection i)) j) 2
      (Labels.patch Z.selection i).μ ≤ C) :
    H.WSize o₀ j 2 ≤
      transferCost Z.selection (FirstJets.gramBound Z.c.C Z.c.a) (ambientFactor Z j) C := by
  rw [DivCurl.MaximalVacuum.WSize,IsRiemannian.scalarLp_univ]
  refine Eq.trans_le (eLpNorm_completion_eq (μ := Harmonic.volumeMeasure H.spatial)
    (H.continuous_WLength j).aestronglyMeasurable 2) ?_
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  exact transfer Z.selection H.spatial (Geometry.one_le_gram Z)
    (Geometry.control O α h s ht hp) _ (H.continuous_WLength j)
    (fun i => ambient O α i (Intrinsic.read f s (label Z.selection i)) j)
    (WLength_bound O α h hs s ht hp H · j) hw

end Curvature.Graph.Intrinsic
