import Curvature.Heat.Resolutions.Strong

/-!
# The chosen Hilbert space of a single leaf

Definition 22.24 (`st:heat-b:resolutions`). Both the scalar field and
the Hilbert space can vary with the leaf. The calculus in each case
comes from the prescribed metric and bundle. The real cases use the
fixed subspace of the corresponding complex conjugation.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Heat.Resolution

/-- A common interface for the real and complex calculi. -/
structure Calculus where
  𝕜 : Type
  [scalar : RCLike 𝕜]
  E : Type
  [group : NormedAddCommGroup E]
  [space : InnerProductSpace 𝕜 E]
  [complete : CompleteSpace E]
  [algebra : Algebra ℝ (E →L[𝕜] E)]
  op : Symbol →ₐ[ℝ] (E →L[𝕜] E)
  bound : ∀ g, ‖op g‖ ≤ ‖g‖
  dense : DenseRange (op coord)

attribute [instance] Calculus.group Calculus.space Calculus.complete Calculus.algebra

namespace Calculus

attribute [local instance] InnerProductSpace.complexToReal

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def complex (F : ClosedForm E V) : Calculus where
  𝕜 := ℂ
  E := E
  op := F.op
  bound := F.norm_op_le
  dense := by rw [F.op_coord]; exact F.resolvent_dense

def real {F : ClosedForm E V} (A : F.Conjugation) : Calculus where
  𝕜 := ℝ
  E := A.ambient.fixed
  op := A.op
  bound := A.norm_op_le
  dense := by rw [A.op_coord]; exact A.resolvent_dense

end Calculus

inductive Choice
  | realSection
  | complexSection
  | realCovector
  | complexCovector

structure Leaf where
  constant : ℝ
  plane : Plane.Comparable constant
  bundle : Plane.BundleData
  choice : Choice

namespace Leaf

set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

def calculus (L : Leaf) : Calculus :=
  match L.choice with
  | .realSection => Calculus.real (L.bundle.realForm L.plane)
  | .complexSection => Calculus.complex (L.bundle.closedForm L.plane)
  | .realCovector => Calculus.real (L.bundle.realForm₁ L.plane)
  | .complexCovector => Calculus.complex (L.bundle.formClosed L.plane)

abbrev Carrier (L : Leaf) := L.calculus.E

variable (L : Leaf)

def heat (p : Profiles) (j : ℕ) (x : L.Carrier) : L.Carrier :=
  letI := L.calculus.scalar
  p.H L.calculus.op j x

def spectral (χ : Bands.Cutoff) (k : ℕ) (x : L.Carrier) : L.Carrier :=
  letI := L.calculus.scalar
  χ.project L.calculus.op k x

theorem heat_sum (p : Profiles) (x : L.Carrier) : HasSum (fun j => L.heat p j x) x :=
  letI := L.calculus.scalar
  p.resolution L.calculus.op L.calculus.bound L.calculus.dense x

theorem spectral_sum (χ : Bands.Cutoff) (x : L.Carrier) : HasSum (fun k => L.spectral χ k x) x :=
  letI := L.calculus.scalar
  χ.band_hasSum L.calculus.op L.calculus.bound L.calculus.dense x

end Leaf
end Curvature.Heat.Resolution
