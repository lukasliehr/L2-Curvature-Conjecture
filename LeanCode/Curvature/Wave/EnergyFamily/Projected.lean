import Curvature.Wave.EnergyFamily.Bounds

/-!
# Energy inequality for the commuted projected equations

For `st:a3-linear-wave:support-independent`, self-adjointness moves the
projection off of the lower-order term. The same contraction bounds
both that term and the spatial correction terms with no loss depending
on the cutoff. The scalar coefficient is exactly (d+3)M/2.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Wave
open Sobolev (axis)

variable {d q : ℕ} {ι : Type*} {M : ℝ} {P : L d q →L[ℝ] L d q}

private theorem projected_pairing {A : Coeff d q} (hA : ‖A‖ ≤ M)
    (hp : ∀ u, ‖P u‖ ≤ ‖u‖) (u : L d q) :
    |⟪multiply A (P u),P u⟫| ≤ M * ‖u‖^2 :=
  (multiply_pairing_le hA (P u)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hp u) 2)
      ((norm_nonneg A).trans hA))

private theorem projected_rate {A C : Coeff d q} {B : Fin d → Coeff d q}
    (hA : ‖A‖ ≤ M) (hB : ∀ j, ‖B j‖ ≤ M) (hC : ‖C‖ ≤ M)
    (hs : IsSelfAdjoint P) (hp : ∀ u, ‖P u‖ ≤ ‖u‖) (u g : L d q) :
    ⟪g - P (multiply C (P u)),u⟫ + 1/2 * ⟪multiply A u,u⟫ +
      1/2 * (∑ j, ⟪multiply (B j) (P u),P u⟫) ≤
        ((d : ℝ)+3) / 2 * M * ‖u‖^2 + ⟪u,g⟫ := by
  have ha := (le_abs_self _).trans (multiply_pairing_le hA u)
  have hc := (neg_le_abs _).trans (projected_pairing hC hp u)
  have hb : ∑ j, ⟪multiply (B j) (P u),P u⟫ ≤ (d : ℝ) * (M * ‖u‖^2) := by
    refine (Finset.sum_le_sum fun j _ =>
      (le_abs_self _).trans (projected_pairing (hB j) hp u)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he (v : L d q) : ⟪P v,u⟫ = ⟪v,P u⟫ := hs.isSymmetric _ _
  rw [inner_sub_left,he,real_inner_comm g]
  linarith only [ha,hb,hc]

variable {T lam Λ : ℝ} {a a' c : ℝ → Coeff d q} {b b' : Fin d → ℝ → Coeff d q}
    {R : H d q 1 →L[ℝ] H d q 1} {u : ι → ℝ → H d q 1} {v g : ι → ℝ → L d q}

/-- Integrated estimates may use this result with the identity or any
self-adjoint contraction preserving H¹. The force g includes all the
commutators but excludes the projected zeroth-order term. -/
theorem projected_energy (S : Finset ι) (hT : 0 < T)
    (ha : ContinuousOn a' (Icc 0 T))
    (hdt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => a s x) (a' t x) (Icc 0 T) t)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, IsSelfAdjoint (a t x))
    (hb : ∀ t ∈ Icc 0 T, ∀ j x, IsSelfAdjoint (b j t x))
    (hx : ∀ t ∈ Icc 0 T, ∀ j x, HasLineDerivAt ℝ (b j t) (b' j t x) x (axis j))
    (hco : ∀ t ∈ Icc 0 T, ∀ x w, lam * ‖w‖^2 ≤ ⟪w,a t x w⟫ ∧ ⟪w,a t x w⟫ ≤ Λ * ‖w‖^2)
    (hA : ∀ t ∈ Icc 0 T, ‖a' t‖ ≤ M)
    (hB : ∀ t ∈ Icc 0 T, ∀ j, ‖b' j t‖ ≤ M)
    (hC : ∀ t ∈ Icc 0 T, ‖c t‖ ≤ M)
    (hp : IsSelfAdjoint P) (hp' : ∀ w, ‖P w‖ ≤ ‖w‖)
    (hr : ∀ w, value (R w) = P (value w))
    (hu : ∀ i ∈ S, ContinuousOn (u i) (Icc 0 T)) (hv : ∀ i ∈ S, ContinuousOn (v i) (Icc 0 T))
    (hd : ∀ i ∈ S, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => value (u i s)) (v i t) (Icc 0 T) t)
    (heq : ∀ i ∈ S, ∀ t ∈ Icc 0 T, multiply (a t) (v i t) +
      P (∑ j, multiply (b j t) (weakD j (R (u i t)))) =
        g i t - P (multiply (c t) (value (R (u i t))))) :
    ∃ D : ℝ → ℝ, ContinuousOn D (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (familyEnergy S a u) (D t) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T,
        let U := familyNorm S (fun i => value (u i t))
        D t ≤ ((d : ℝ)+3)/2 * M * U^2 + U * familyNorm S (fun i => g i t) ∧
        lam * U^2 ≤ 2 * familyEnergy S a u t ∧ 2 * familyEnergy S a u t ≤ Λ * U^2 := by
  let w := fun i t => value (u i t)
  let r := fun i t => ⟪g i t - P (multiply (c t) (value (R (u i t)))),w i t⟫ +
    1/2 * ⟪multiply (a' t) (w i t),w i t⟫ +
    1/2 * ∑ j, ⟪multiply (b' j t) (P (w i t)),P (w i t)⟫
  obtain ⟨hc,hd'⟩ := family_energy_derivative S (a := a) (u := u) (r := r) hT
    (fun i hi => sobolev_energy (g := fun t => g i t - P (multiply (c t) (value (R (u i t)))))
      hT ha hdt hs hb hx hp hr (hu i hi) (hv i hi) (hd i hi) (heq i hi))
  refine ⟨_,hc,hd',fun t ht => ⟨?_,family_energy_bounds S (hco t ht)⟩⟩
  let k := ((d : ℝ)+3)/2 * M
  have he (i : ι) : r i t ≤ k * ‖w i t‖^2 + ⟪w i t,g i t⟫ := by
    dsimp only [r]
    rw [hr]
    exact projected_rate (hA t ht) (hB t ht) (hC t ht) hp hp' (w i t) (g i t)
  refine (Finset.sum_le_sum fun i _ => he i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,familyNorm_sq]
  exact add_le_add_right (family_pairing_le S (fun i => w i t) (fun i => g i t)) _

end Curvature.Wave
