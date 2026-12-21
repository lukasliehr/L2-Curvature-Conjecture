import Curvature.Wave.EnergyFamily.Coordinate
import Curvature.Wave.EnergyFamily.Fibre
import Curvature.Wave.EnergyFamily.Projected

/-!
# Integrated energy in an arbitrary real Euclidean fibre

Lemma 27.30 (`st:fd029-1:energy-family`). The finite-dimensional target
may be any real inner product space. An orthonormal basis identifies
the original L² and H¹ paths with their coordinate versions and
preserves the operator norm of the combined coefficient. The equations
of L² classes are stated as almost everywhere identities at each time.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section

namespace Curvature.Wave

open Sobolev
open Fibre (Field)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} {ι : Type*} {T lam Λ : ℝ} {a a' : ℝ → Field d E}
    {b b' : Fin d → ℝ → Field d E} {u : ι → ℝ → Hs.realSpace 1 d E}
    {v g : ι → ℝ → L2Class d E}

theorem energy_family_euclidean (S : Finset ι) (hT : 0 < T) (hl : 0 < lam)
    (ha : ContinuousOn a' (Icc 0 T)) (hc : ∀ j, ContinuousOn (b' j) (Icc 0 T))
    (hdt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => a s x) (a' t x) (Icc 0 T) t)
    (hs : ∀ t ∈ Icc 0 T, ∀ x y z, ⟪a t x y,z⟫ = ⟪y,a t x z⟫)
    (hb : ∀ t ∈ Icc 0 T, ∀ j x y z, ⟪b j t x y,z⟫ = ⟪y,b j t x z⟫)
    (hx : ∀ t ∈ Icc 0 T, ∀ j x, HasLineDerivAt ℝ (b j t) (b' j t x) x (axis j))
    (hco : ∀ t ∈ Icc 0 T, ∀ x w, lam * ‖w‖^2 ≤ ⟪w,a t x w⟫ ∧ ⟪w,a t x w⟫ ≤ Λ * ‖w‖^2)
    (hu : ∀ i ∈ S, ContinuousOn (u i) (Icc 0 T))
    (hv : ∀ i ∈ S, ContinuousOn (v i) (Icc 0 T))
    (hg : ∀ i ∈ S, ContinuousOn (g i) (Icc 0 T))
    (hd : ∀ i ∈ S, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => Hs.realPhysical zero_le_one (u i s)) (v i t) (Icc 0 T) t)
    (heq : ∀ i ∈ S, ∀ t ∈ Icc 0 T, ∃ w : Fin d → L2Class d E,
      (∀ j, HasWeakDeriv volume ⊤ [axis j] (Hs.realPhysical zero_le_one (u i t)) (w j)) ∧
        ∀ᵐ x ∂volume, a t x (v i t x) + ∑ j, b j t x (w j x) = g i t x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    familyNorm S (fun i => Hs.realPhysical zero_le_one (u i t)) ≤
      Real.sqrt (Λ / lam) * familyNorm S (fun i => Hs.realPhysical zero_le_one (u i 0)) +
      lam⁻¹ * ∫ s in (0:ℝ)..t,
        familyCost T a' b' * familyNorm S (fun i => Hs.realPhysical zero_le_one (u i s)) +
          familyNorm S (fun i => g i s) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  let R := Fibre.coeff (d := d) e
  let D := Fibre.l2 (d := d) e
  let H₁ := Fibre.h1 (d := d) e
  have he (i) (hi : i ∈ S) (s) (hs : s ∈ Icc 0 T) :
      multiply (R (a s)) (D (v i s)) + ∑ j, multiply (R (b j s)) (weakD j (H₁ (u i s))) =
        D (g i s) := by
    obtain ⟨w,hw,hh⟩ := heq i hi s hs
    exact Fibre.equation e (a s) (fun j => b j s) _ _ _ w hw hh
  have ht' (s) (hs : s ∈ Icc 0 T) (x) :
      HasDerivWithinAt (fun r => R (a r) x) (R (a' s) x) (Icc 0 T) s :=
    (Fibre.operator e).hasFDerivAt.comp_hasDerivWithinAt s (hdt s hs x)
  have hx' (s) (hs : s ∈ Icc 0 T) (j) (x) :
      HasLineDerivAt ℝ (R (b j s)) (R (b' j s) x) x (axis j) :=
    (Fibre.operator e).hasFDerivAt.comp_hasDerivAt 0 (hx s hs j x)
  have hd' (i) (hi : i ∈ S) (s) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun r => value (H₁ (u i r))) (D (v i s)) (Icc 0 T) s := by
    simp only [H₁,Fibre.h1_value]
    exact D.hasFDerivAt.comp_hasDerivWithinAt s (hd i hi s hs)
  have hf := energy_family S (a := R ∘ a) (a' := R ∘ a')
    (b := fun j => R ∘ b j) (b' := fun j => R ∘ b' j)
    (u := fun i => H₁ ∘ u i) (v := fun i => D ∘ v i) (g := fun i => D ∘ g i)
    hT hl (R.continuous.comp_continuousOn ha) (fun j => R.continuous.comp_continuousOn (hc j))
    ht' (fun s h x => Fibre.operator_symmetric e (hs s h x))
    (fun s h j x => Fibre.operator_symmetric e (hb s h j x)) hx'
    (fun s h x => Fibre.operator_bounds e (hco s h x))
    (fun i hi => H₁.continuous.comp_continuousOn (hu i hi))
    (fun i hi => D.continuous.comp_continuousOn (hv i hi))
    (fun i hi => D.continuous.comp_continuousOn (hg i hi)) hd' he ht
  simp only [R,Fibre.cost_eq,H₁,D,Function.comp_apply,Fibre.h1_value,
    familyNorm,Fibre.l2_norm] at hf
  exact hf

end Curvature.Wave
