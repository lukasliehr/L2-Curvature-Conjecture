import Curvature.Wave.EnergyFamily.Cost
import Curvature.Wave.EnergyFamily.Bounds
import Curvature.Wave.EnergyFamily.SquareRoot

/-!
# Integrated square-root energy for a finite system family

Lemma 27.30 (`st:fd029-1:energy-family`). Work in orthonormal coordinates
on the finite-dimensional real Euclidean fibre. The estimate is valid in
every spatial dimension, and in particular on ℝ³. Keep the sum of the
coefficient derivatives inside the operator norm. The square-root
estimate permits vanishing energy and zero data.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section

namespace Curvature.Wave
open Sobolev (axis)

variable {d q : ℕ} {ι : Type*} {T lam Λ M : ℝ} {a a' : ℝ → Coeff d q}
    {b b' : Fin d → ℝ → Coeff d q} {u : ι → ℝ → H d q 1} {v g : ι → ℝ → L d q}

/-- An arbitrary uniform upper bound for the combined correction
coefficient suffices. -/
theorem energy_family_le (S : Finset ι) (hT : 0 < T) (hl : 0 < lam)
    (ha : ContinuousOn a' (Icc 0 T))
    (hdt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => a s x) (a' t x) (Icc 0 T) t)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, IsSelfAdjoint (a t x))
    (hb : ∀ t ∈ Icc 0 T, ∀ j x, IsSelfAdjoint (b j t x))
    (hx : ∀ t ∈ Icc 0 T, ∀ j x, HasLineDerivAt ℝ (b j t) (b' j t x) x (axis j))
    (hco : ∀ t ∈ Icc 0 T, ∀ x w, lam * ‖w‖^2 ≤ ⟪w,a t x w⟫ ∧ ⟪w,a t x w⟫ ≤ Λ * ‖w‖^2)
    (hM : ∀ t ∈ Icc 0 T, ‖familyCorrection a' b' t‖ ≤ M)
    (hu : ∀ i ∈ S, ContinuousOn (u i) (Icc 0 T)) (hv : ∀ i ∈ S, ContinuousOn (v i) (Icc 0 T))
    (hg : ∀ i ∈ S, ContinuousOn (g i) (Icc 0 T))
    (hd : ∀ i ∈ S, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => value (u i s)) (v i t) (Icc 0 T) t)
    (heq : ∀ i ∈ S, ∀ t ∈ Icc 0 T, multiply (a t) (v i t) +
      (∑ j, multiply (b j t) (weakD j (u i t))) = g i t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    familyNorm S (fun i => value (u i t)) ≤
      Real.sqrt (Λ / lam) * familyNorm S (fun i => value (u i 0)) +
      lam⁻¹ * ∫ s in (0:ℝ)..t,
        M * familyNorm S (fun i => value (u i s)) + familyNorm S (fun i => g i s) := by
  let w := fun i s => value (u i s)
  let r := fun i s => ⟪g i s,w i s⟫ + ⟪multiply (familyCorrection a' b' s) (w i s),w i s⟫
  have hp : IsSelfAdjoint (ContinuousLinearMap.id ℝ (L d q)) :=
    LinearMap.IsSymmetric.isSelfAdjoint (fun _ _ => rfl)
  have he (i) (hi : i ∈ S) :
      ContDiffOn ℝ 1 (sliceEnergy a (u i)) (Icc 0 T) ∧
        ∀ s ∈ Icc 0 T, HasDerivWithinAt (sliceEnergy a (u i)) (r i s) (Icc 0 T) s := by
    obtain ⟨hc,hh⟩ := sobolev_energy (R := ContinuousLinearMap.id ℝ _) (g := g i)
      hT ha hdt hs hb hx hp (fun _ => rfl) (hu i hi) (hv i hi) (hd i hi) (heq i hi)
    refine ⟨hc,fun s h => ?_⟩
    have hh' := hh s h
    simp only [ContinuousLinearMap.id_apply,add_assoc,identity_correction] at hh'
    exact hh'
  obtain ⟨hc,hd'⟩ := family_energy_derivative S hT he
  let U := fun s => familyNorm S (fun i => w i s)
  let G := fun s => familyNorm S (fun i => g i s)
  have hU : ContinuousOn U (Icc 0 T) :=
    familyNorm_continuous S (u := w) fun i hi =>
      (value (d := d) (q := q)).continuous.comp_continuousOn (hu i hi)
  have hG : ContinuousOn G (Icc 0 T) := familyNorm_continuous S hg
  have hm : 0 ≤ M := (norm_nonneg (familyCorrection a' b' 0)).trans (hM 0 (left_mem_Icc.mpr hT.le))
  refine integrated_energy (u := U) (F := fun s => M * U s + G s) hl ht
    (familyNorm_nonneg S _) hc hd' ((continuousOn_const.mul hU).add hG)
    (fun s _ => add_nonneg (mul_nonneg hm (familyNorm_nonneg S _)) (familyNorm_nonneg S _))
    (fun s h => family_energy_bounds S (hco s h)) ?_
  intro s h
  have h₁ : ∑ i ∈ S, ⟪g i s,w i s⟫ ≤ G s * U s :=
    family_pairing_le S (fun i => g i s) (fun i => w i s)
  have h₂ : ∑ i ∈ S, ⟪multiply (familyCorrection a' b' s) (w i s),w i s⟫ ≤ M * U s ^ 2 := by
    unfold U
    rw [familyNorm_sq,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (multiply_pairing_le (hM s h) (w i s))
  dsimp only [r]
  rw [Finset.sum_add_distrib]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The coefficient in Lemma 27.30 is the supremum over time and space
of the pointwise operator norm of the half divergence. -/
theorem energy_family (S : Finset ι) (hT : 0 < T) (hl : 0 < lam)
    (ha : ContinuousOn a' (Icc 0 T)) (hc : ∀ j, ContinuousOn (b' j) (Icc 0 T))
    (hdt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => a s x) (a' t x) (Icc 0 T) t)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, IsSelfAdjoint (a t x))
    (hb : ∀ t ∈ Icc 0 T, ∀ j x, IsSelfAdjoint (b j t x))
    (hx : ∀ t ∈ Icc 0 T, ∀ j x, HasLineDerivAt ℝ (b j t) (b' j t x) x (axis j))
    (hco : ∀ t ∈ Icc 0 T, ∀ x w, lam * ‖w‖^2 ≤ ⟪w,a t x w⟫ ∧ ⟪w,a t x w⟫ ≤ Λ * ‖w‖^2)
    (hu : ∀ i ∈ S, ContinuousOn (u i) (Icc 0 T)) (hv : ∀ i ∈ S, ContinuousOn (v i) (Icc 0 T))
    (hg : ∀ i ∈ S, ContinuousOn (g i) (Icc 0 T))
    (hd : ∀ i ∈ S, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => value (u i s)) (v i t) (Icc 0 T) t)
    (heq : ∀ i ∈ S, ∀ t ∈ Icc 0 T, multiply (a t) (v i t) +
      (∑ j, multiply (b j t) (weakD j (u i t))) = g i t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    familyNorm S (fun i => value (u i t)) ≤
      Real.sqrt (Λ / lam) * familyNorm S (fun i => value (u i 0)) +
      lam⁻¹ * ∫ s in (0:ℝ)..t,
        familyCost T a' b' * familyNorm S (fun i => value (u i s)) +
          familyNorm S (fun i => g i s) :=
  energy_family_le S hT hl ha hdt hs hb hx hco
    (fun _ hs' => familyCorrection_le ha hc hs') hu hv hg hd heq ht

end Curvature.Wave
