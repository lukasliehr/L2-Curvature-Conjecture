import Curvature.Registration.NormalizedInput.Tests

/-!
# Signed input with a fixed normalized potential

Definition `st:fm195-1:signed-inputs`. For both signs and every
eligible joined pair, the extra tests hold for the existing potential
on the existing reference frame. Forgetting the tests returns exactly
the signed input used for registration.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup ReferenceData)
universe u v
variable {c : Choices} {s : Setup c} {M η cStar Cext : ℝ}

theorem SignedWitness.weak_potential {terminal : Bool} (W : SignedWitness terminal M η) :
    W.R.PotentialTests := W.R.potential_tests W.bounds.potential

theorem SignedWitness.skew_potential {terminal : Bool} (W : SignedWitness terminal M η)
    (l : Spatial) (p : W.R.M) :
    (WeylArray.lorentz * W.R.potential.B l p).transpose =
      -(WeylArray.lorentz * W.R.potential.B l p) :=
  (Cartan.skew_lorentz_iff _).mp (W.R.potential.skew l p)

-- Reference manifolds and coefficient labels have independent universes.
set_option linter.checkUnivs false in
structure NormalizedInput (s : Setup c) (cStar Cext M η : ℝ)
    extends SignedReference.{u,v} s cStar Cext M η where
  tests : ∀ z, (assign z).plus.R.PotentialTests ∧ (assign z).minus.R.PotentialTests

def SignedReference.normalized (B : SignedReference.{u,v} s cStar Cext M η) :
    NormalizedInput.{u,v} s cStar Cext M η where
  toSignedReference := B
  tests z := ⟨(B.assign z).plus.weak_potential,(B.assign z).minus.weak_potential⟩

theorem SignedReference.normalized_projection (B : SignedReference s cStar Cext M η) :
    B.normalized.toSignedReference = B := rfl

namespace NormalizedInput

variable (B : NormalizedInput s cStar Cext M η)

theorem recover : B.toSignedReference.normalized = B := rfl

theorem pair_tests (D : ReferenceData s) (h : (joined D).size ≤ ENNReal.ofReal (cStar * η)) :
    let W := B.toSignedReference.pair D h
    W.plus.For D ∧ W.minus.For D ∧ W.plus.R.PotentialTests ∧ W.minus.R.PotentialTests := by
  obtain ⟨hp,hm⟩ := B.toSignedReference.pair_valid D h
  exact ⟨hp,hm,B.tests ⟨joined D,⟨⟨D,rfl⟩,h⟩⟩⟩

end NormalizedInput
end Curvature.Registration
