import Curvature.Graph.Jacobi.Charts
import Curvature.Graph.FirstJets.Pullback

/-!
# The Jacobi differential on the working strip

Lemma `st:graph-a:jacobi`. The pointwise identity for arbitrary
product and wave charts specializes to each extended label patch.
The formula holds on all bilinear Hessian arrays and hence on the
symmetric subspace.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation
noncomputable section

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false


namespace Curvature.Graph.Jacobi

open Sobolev (axis)
open NormalFoliation (Block time space k sliceGamma)
open RicciCoordinates (Mat)
local notation "b₀" => Initial.basis
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,Param)


open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Strip.Index Z) {x : X}

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem domain_subset :
    FirstJets.domain Z i ⊆ (Z.params.interval : Set ℝ) ×ˢ (Labels.label Z.selection i).target :=
  fun _ hz => ⟨hz.1,Labels.extended_target Z.selection i hz.2⟩

theorem strip_zero (hx : x ∈ Labels.extended Z.selection i) :
    evaluation (Strip.metric O α i) (Strip.path O α i) x 0 = 0 :=
  initial_value (O.collar α) (Labels.label_atlas Z.selection i) (FirstJets.pullback O α i)
    (domain_subset i) (FirstJets.mem_domain i (Strip.zero_mem Z) hx)

theorem strip_differentiable (hx : x ∈ Labels.extended Z.selection i) :
    DifferentiableAt ℝ (evaluation (Strip.metric O α i) (Strip.path O α i) x) 0 :=
  initial_differentiable (O.collar α) (Labels.label_atlas Z.selection i)
    (FirstJets.pullback O α i) (domain_subset i) (FirstJets.mem_domain i (Strip.zero_mem Z) hx)

theorem strip_derivative (hx : x ∈ Labels.extended Z.selection i) (d : ℝ) (p : Slope) (Q : Hess) :
    fderiv ℝ (evaluation (Strip.metric O α i) (Strip.path O α i) x) 0 (d,p,Q) =
      linear (Harmonic.metricMatrix (Labels.label Z.selection i) (P.g α)) x
        (Initial.normSq (P.metric α) (P.k α) ((Labels.label Z.selection i).symm x)) d p Q :=
  initial_derivative (O.collar α) (Labels.label_atlas Z.selection i)
    (FirstJets.pullback O α i) (domain_subset i) (FirstJets.mem_domain i (Strip.zero_mem Z) hx)
    d p Q

end Curvature.Graph.Jacobi
