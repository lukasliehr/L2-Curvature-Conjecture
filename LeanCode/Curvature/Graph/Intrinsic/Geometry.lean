import Curvature.Graph.Intrinsic.Geometry.Complete
import Curvature.Graph.Intrinsic.Geometry.Volume
import Curvature.Introduction.Development.Slabs.Basic

/-!
# Uniform geometry of an entire spacelike graph

Step 3 of `st:a15-induced:persistence`. The manifold is the original
label manifold. Completeness supplies a compact smooth cutoff
sequence with derivative bound 3/(m+1). The volume-radius constant
is fixed before choosing the member and time.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Graph.Intrinsic.Geometry
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working extended)
open Harmonic (volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]

open WaveAtlas (Input)
open WaveAtlas.Construction (Plan Output)
open FirstJets (gramBound graphForm baseMetric ν)
open scoped Curvature.NormalFoliation
local notation "A₄" => 𝓘(ℝ,ℝ × X)
variable [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {n : ℕ} {L : Layout Y r R n}
    {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A)
    {J : TopologicalSpace.Opens ℝ} {f : J × Y → Z.params.interval}
    (h : Clock.Ordered X f) (s : J)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable [MeasurableSpace Y] [BorelSpace Y]
    (ht : ∀ y, (f (s,y)).val ∈ Strip.times Z)
    (hp : ∀ i, ∀ x ∈ extended Z.selection i,
      ‖fderiv ℝ (Intrinsic.read f s (label Z.selection i)) x‖ ≤ FirstJets.slope Z.c.C Z.c.a)

    (hA : IsRiemannian I (inducedField I A₄ (graph f s) (O.collar α).d.metric))

include h ht hp

theorem uniform :
    hA.LengthComplete ∧ Nonempty hA.CutoffSequence ∧
      ENNReal.ofReal (lower r (gramBound Z.c.C Z.c.a)) ≤ volumeRadius hA 1 := by
  have hc := complete O α h s ht hp hA
  exact ⟨hc,⟨(hA.cutoff_sequence_of_complete hc).choose⟩,
    volume_lower Z.selection hA (one_le_gram Z) (control O α h s ht hp)⟩

end Curvature.Graph.Intrinsic.Geometry
