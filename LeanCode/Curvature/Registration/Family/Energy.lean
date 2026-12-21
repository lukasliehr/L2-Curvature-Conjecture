import Curvature.Registration.Family.Energy.Witness
import Curvature.Registration.Family.Scalar

/-!
# Scalar energy on a registered strip

Lemma 130.7 (`st:fm195-2:strip-energy`). The construction is uniform
over all physical developments, extensions, members, array sizes and
fields. A member can be used without the rest of the cover. The
restriction to a closed strip is inside the original signed slab.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family

open Extension.Classical (Choices Setup)
universe u v w z a b r

theorem Base.strip_energy {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ)
    (hz : I.Smooth z) (hη : η ≤ Energy.threshold F.C' M) :
    I.EnergyBounds z (Energy.factor F.Λ) :=
  I.estimate_of_faces z hz hη (I.flux_eq z hz)

theorem energyWitness (Λ C' M : ℝ) (_hΛ : 1 ≤ Λ) (_hC : 1 ≤ C') (hM : 1 ≤ M) :
    EnergyWitness.{u,v,w,z,a,b,r} Λ C' M (Energy.threshold C' M) (Energy.factor Λ) := by
  obtain ⟨hs,hb⟩ := Energy.choices hM C' Λ
  refine ⟨hs,hb,?_⟩
  intro c s cStar Cext η K v₀ F W A hΛ hC hη I ι hι f hf
  rw [← hΛ]
  rw [← hC] at hη
  exact I.strip_energy f hf hη

theorem strip_energy (Λ C' M : ℝ) (hΛ : 1 ≤ Λ) (hC : 1 ≤ C') (hM : 1 ≤ M) :
    ∃ ηE ME, EnergyWitness.{u,v,w,z,a,b,r} Λ C' M ηE ME :=
  ⟨_,_,energyWitness Λ C' M hΛ hC hM⟩

end Curvature.Registration.Family
