import Curvature.WaveAtlas.Patch.Basic
import Curvature.WaveAtlas.Input

/-!
# Filled patch families and their clock orientation

Definition `st:fd203-3:patch`. The time and first derivative
bounds are common constants even for the empty family. The
signature and the orientation of the clock follow on the
entire slab from the canonical coefficient region.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Einstein (metric)
open Einstein.Iteration (openSlab)
open Sobolev (axis)

namespace Patch

variable {Λ T J : ℝ} {Ω : Set X} {h k : Einstein.CanonicalData.Field}
    {G : Einstein.X → Einstein.Sym 4} (P : Patch Λ T J Ω h k G)

include P

theorem full_setting : Einstein.NormalFlow.Setting (2*Λ) (2*T) univ G :=
  ⟨by linarith [P.lambda],by linarith [P.time.1],isOpen_univ,
    by rw [Einstein.NormalFlow.slab_univ]; exact P.smooth,
    by rw [Einstein.NormalFlow.slab_univ]; exact P.region⟩

theorem orientation {z : Einstein.X} (hz : z ∈ openSlab (2*T)) :
    Symmetric.negativeIndex (G z).val = 1 ∧ Symmetric.positiveIndex (G z).val = 3 ∧
    metric G z (axis 0) (axis 0) < 0 ∧ metric G z (Einstein.NormalFlow.gradient G z) (Einstein.NormalFlow.gradient G z) < 0 ∧
      0 < metric G z (Einstein.NormalFlow.gradient G z) (axis 0) := by
  have he := (outer P.lambda).signature (P.region hz)
  rw [Einstein.metric_axis]
  exact ⟨he.1,he.2.1,he.2.2.1,
    P.full_setting.gradient_past (by rw [Einstein.NormalFlow.slab_univ]; exact hz)⟩

end Patch

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold 𝓘(ℝ,X) ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}

structure PatchFamily (P : Input L A Λ M B) (C : Cutoffs L) (T J : ℝ) where
  time : T ∈ Ioc (0:ℝ) 1
  bound : 1 ≤ J
  G : A → L.Patches → Einstein.X → Einstein.Sym 4
  patch : ∀ α i, Patch Λ T J (Domains.Ω r R i)
    (C.first (P.g α) i) (C.second (P.k α) i) (G α i)

end Curvature.WaveAtlas
