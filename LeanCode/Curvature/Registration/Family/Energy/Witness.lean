import Curvature.Registration.Family.Energy.Ambient

/-!
# Uniform witnesses for scalar strip energy

Lemma 130.7 (`st:fm195-2:strip-energy`). The choice works for all
individual members, independently of the size of the cover. Keep
the extension, development, witness and component array after the
uniform constants.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family

open Extension.Classical (Choices Setup)
universe u v w z a b r

structure EnergyWitness (Λ C' M ηE ME : ℝ) : Prop where
  size : ηE ∈ Ioc (0:ℝ) 1
  constant : 1 ≤ ME
  strip : ∀ {c : Choices} {s : Setup c} {cStar Cext η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η},
    F.Λ = Λ → F.C' = C' → η ≤ ηE → ∀ (I : Base W F A) {ι : Type r} [Fintype ι]
      (z : ι → I.cap.R.M → ℝ), I.Smooth z → I.EnergyBounds z ME

end Curvature.Registration.Family
