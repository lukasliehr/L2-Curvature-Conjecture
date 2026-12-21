import Curvature.Wave.EnergyFamily.Projected
import Curvature.Wave.EnergyBound
import Curvature.Wave.FrequencyCutoff

/-!
# Uniqueness at one spatial derivative

For `st:a3-linear-wave:euclidean`, specialize the Sobolev energy
calculation to the identity projection and one homogeneous equation.
An integrating factor yields zero energy from a zero initial value,
without any spatial support hypothesis or higher derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.LowUniqueness
open Sobolev (axis)

variable {d q : ℕ} {T lam Λ M : ℝ} {a a' c : ℝ → Coeff d q}
    {b b' : Fin d → ℝ → Coeff d q} {u : ℝ → H d q 1} {v : ℝ → L d q}

/-- Zero initial energy and a linear upper bound on the derivative
suffice on every closed prefix of the time interval. -/
theorem zero_energy {E D : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hD : ContinuousOn D (Icc 0 T)) (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (D t) (Icc 0 T) t)
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hr : ∀ t ∈ Icc 0 T, D t ≤ 2 * k * E t)
    (h₀ : E 0 = 0) : ∀ t ∈ Icc 0 T, E t = 0 := by
  intro t ht
  have hs : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right ht.2
  have ha := energy_bound (G := fun _ => 0) ht.1 zero_lt_one hk (hD.mono hs)
    (fun s hu => (hd s (hs hu)).mono hs) (fun s hu => hp s (hs hu)) continuousOn_const
    (fun _ _ => le_rfl) (fun s hu => by simpa using hr s (hs hu))
  have hz : Real.sqrt (E t) ≤ 0 := by simpa [h₀] using ha
  exact (Real.sqrt_eq_zero (hp t ht)).mp (le_antisymm hz (Real.sqrt_nonneg _))

/-- The factor 2 in the rate estimate comes from the convention
E = ⟪A⁰u,u⟫/2. -/
theorem homogeneous (hT : 0 < T) (hl : 0 < lam) (hM : 0 ≤ M)
    (ha : ContinuousOn a' (Icc 0 T))
    (hdt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => a s x) (a' t x) (Icc 0 T) t)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, IsSelfAdjoint (a t x))
    (hb : ∀ t ∈ Icc 0 T, ∀ j x, IsSelfAdjoint (b j t x))
    (hx : ∀ t ∈ Icc 0 T, ∀ j x, HasLineDerivAt ℝ (b j t) (b' j t x) x (axis j))
    (hco : ∀ t ∈ Icc 0 T, ∀ x w, lam * ‖w‖^2 ≤ ⟪w,a t x w⟫ ∧ ⟪w,a t x w⟫ ≤ Λ * ‖w‖^2)
    (hA : ∀ t ∈ Icc 0 T, ‖a' t‖ ≤ M)
    (hB : ∀ t ∈ Icc 0 T, ∀ j, ‖b' j t‖ ≤ M)
    (hC : ∀ t ∈ Icc 0 T, ‖c t‖ ≤ M)
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => value (u s)) (v t) (Icc 0 T) t)
    (he : ∀ t ∈ Icc 0 T, multiply (a t) (v t) +
      (∑ j, multiply (b j t) (weakD j (u t))) + multiply (c t) (value (u t)) = 0)
    (h₀ : value (u 0) = 0) : ∀ t ∈ Icc 0 T, u t = 0 := by
  let P : Cutoff := none
  let E := sliceEnergy a u
  let K := ((d:ℝ)+3)/2*M
  have hk : 0 ≤ K := by unfold K; positivity
  obtain ⟨D,hD,hE,hR⟩ := projected_energy (ι := Unit) {()} (u := fun _ => u)
    (v := fun _ => v) (g := fun _ _ => 0) (R := P.H 1) hT ha hdt hs hb hx hco hA hB hC
    P.selfAdjoint P.L_norm P.value_eq (fun _ _ => hu) (fun _ _ => hv) (fun _ _ => hd)
    (fun _ _ t ht => eq_sub_iff_add_eq.mpr (he t ht))
  have hdE (t) (ht : t ∈ Icc 0 T) : HasDerivWithinAt E (D t) (Icc 0 T) t := by
    have hh : familyEnergy {()} a (fun _ => u) = E := by
      funext s
      simp only [familyEnergy,Finset.sum_singleton,E]
    rw [← hh]
    exact hE t ht
  have hbE (t) (ht : t ∈ Icc 0 T) :
      D t ≤ K * ‖value (u t)‖^2 ∧ lam * ‖value (u t)‖^2 ≤ 2 * E t := by
    have H := hR t ht
    dsimp only at H
    simpa [familyNorm,familyEnergy,K,E] using And.intro H.1 H.2.1
  have heE (t) (ht : t ∈ Icc 0 T) : 0 ≤ E t := by
    have hh := (mul_nonneg hl.le (sq_nonneg _)).trans (hbE t ht).2
    linarith
  have hr (t) (ht : t ∈ Icc 0 T) : D t ≤ 2 * (K / lam) * E t := by
    refine (hbE t ht).1.trans ?_
    have h := mul_le_mul_of_nonneg_left (hbE t ht).2 (div_nonneg hk hl.le)
    rw [← mul_assoc,div_mul_cancel₀ _ hl.ne'] at h
    linarith
  have hz := zero_energy (div_nonneg hk hl.le) hD hdE heE hr (by simp [E,sliceEnergy,h₀])
  intro t ht
  have hh := (hbE t ht).2
  rw [hz t ht,mul_zero] at hh
  apply Sobolev.Hs.realPhysical_injective zero_le_one
  rw [map_zero]
  change value (u t) = 0
  by_contra hn
  exact (mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge hh

end Curvature.Wave.LowUniqueness
