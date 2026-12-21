import Curvature.WaveAtlas.Product.Equations
import Curvature.WaveAtlas.Product.Diffeomorph
import Curvature.WaveAtlas.Product.Clock

/-!
# Assembling an overlapping family of normal wave charts

First recover the block metric, then use the same local isometry
to verify both intrinsic equations and transport the initial forms.
The construction is on the given smooth product manifold.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.PatchFamily

open Harmonic (X)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {r R a Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {C : Cutoffs L}
    (Q : PatchFamily P C T J)

theorem of_overlap (ha : 0 < a) (hT : 2*a < T) (hc : Flow.c Λ*T ≤ r/32)
    (α : A) (he : Q.Overlap a α) : Nonempty (Q.Product a ha α) := by
  obtain ⟨G,hG⟩ := Q.glue ha hT α he
  let d := (hG.split hT).data ha
  have hd : d.metric = G := (hG.split hT).recovers ha
  have hh : Q.Agrees ha α d.metric := by rw [hd]; exact hG
  have H := representation hh
  exact ⟨⟨d,H,fun p => (H.equations hT hc p).1,fun p => (H.equations hT hc p).2,
    past d,H.unit hT,H.first hT,H.second hT⟩⟩

end Curvature.WaveAtlas.PatchFamily
