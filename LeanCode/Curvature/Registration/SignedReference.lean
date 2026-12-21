import Curvature.Registration.SignedReference.Development
import Curvature.Registration.SignedReference.Controls
import Curvature.Registration.SignedReference.Atoms
import Curvature.Registration.SignedReference.Profile

/-!
# Signed unit reference input for the windows

Definition `st:fm188-1:signed-reference`. The selection map is keyed
by the actual joined Cartesian fields. Thus changing a local extension
without changing the joined pair cannot change the spectra, phases,
products, frames or potentials. The extension threshold is strict.
The weighted size test is a weak inequality on the unscaled fields.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Extension.Classical (Choices Setup ReferenceData Sym eSym multiNorm)
universe u v
variable {c : Choices} {s : Setup c} {M η cStar Cext : ℝ}

abbrev JoinedPair := (X → Sym) × (X → Sym)

def JoinedPair.size (z : JoinedPair) : ℝ≥0∞ :=
  multiNorm ⊤ 2 (-1/2) (fun x => z.1 x - eSym) + multiNorm ⊤ 1 (-3/2) z.2

def joined (D : ReferenceData s) : JoinedPair := (D.g,D.k)

def Eligible (s : Setup c) (cStar η : ℝ) (z : JoinedPair) : Prop :=
  (∃ D : ReferenceData s, joined D = z) ∧ z.size ≤ ENNReal.ofReal (cStar * η)

-- The carrier and the spectral labels belong to independent universes.
set_option linter.checkUnivs false in
structure SignedWitness (terminal : Bool) (M η : ℝ) where
  R : UnitSlab.{u} terminal
  phases : Fin 2 → UnitPhase R
  bounds : R.SignedBounds phases M η
  sources : UnitSources.{u,v} phases
  atoms : SignedAtoms sources (M * η)
  comparable : terminal = true → R.Comparable M

structure SignedWitness.For {terminal : Bool} (W : SignedWitness terminal M η)
    (D : ReferenceData s) : Prop where
  record : W.R.ForwardRecord D
  cap : W.R.Cap D

set_option linter.checkUnivs false in
structure SignedPair (M η : ℝ) where
  plus : SignedWitness.{u,v} false M η
  minus : SignedWitness.{u,v} true M η

set_option linter.checkUnivs false in
structure SignedReference (s : Setup c) (cStar Cext M η : ℝ) where
  factor : 0 < cStar
  extensionConstant : 1 ≤ Cext
  comparison : 1 ≤ M
  size : η ∈ Ioc (0:ℝ) 1
  low : ∀ D : ReferenceData s, (joined D).size ≤ ENNReal.ofReal Cext * D.input.δ
  assign : {z // Eligible s cStar η z} → SignedPair.{u,v} M η
  valid : ∀ D : ReferenceData s, ∀ h : (joined D).size ≤ ENNReal.ofReal (cStar * η),
    let W := assign ⟨joined D,⟨⟨D,rfl⟩,h⟩⟩
    W.plus.For D ∧ W.minus.For D

namespace SignedReference

variable (A : SignedReference s cStar Cext M η)
    (D : ReferenceData s) (h : (joined D).size ≤ ENNReal.ofReal (cStar * η))

def pair : SignedPair M η := A.assign ⟨joined D,⟨⟨D,rfl⟩,h⟩⟩

theorem pair_valid : (A.pair D h).plus.For D ∧ (A.pair D h).minus.For D := A.valid D h

theorem pair_eq {D' : ReferenceData s} (h' : (joined D').size ≤ ENNReal.ofReal (cStar * η))
    (he : joined D = joined D') : A.pair D h = A.pair D' h' :=
  congrArg A.assign (Subtype.ext he)

theorem agreement :
    EqOn D.g D.input.g (Metric.closedBall 0 1) ∧ EqOn D.k D.input.k (Metric.closedBall 0 1) :=
  D.agreement

theorem both_signs (r : ℝ) (hr : r = 1 ∨ r = -1) : D.fields.Signed r :=
  D.conclusion.1.2.1 r hr

end SignedReference
end Curvature.Registration
