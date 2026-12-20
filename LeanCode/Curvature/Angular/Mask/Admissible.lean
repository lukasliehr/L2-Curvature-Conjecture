import Curvature.Angular.Mask.Weights

/-!
# Transport of near and far regions

The chord bounds are imposed on the forward map. The mask is evaluated by
composing with its inverse in both variables. The resulting separation scale
uses the same distortion constant for the entire sphere.
-/

open Filter MeasureTheory Metric

noncomputable section

namespace Curvature.Angular

def transportedMask (M : Sphere ≃ᵐ Sphere) (m₀ : Sphere × Sphere → ℝ)
    (p : Sphere × Sphere) : ℝ := m₀ (M.symm p.1, M.symm p.2)

variable {Γ : Finset Sphere} {ρ c r K : ℝ} {η : Sphere → Sphere → ℝ}
  {M : Sphere ≃ᵐ Sphere}

theorem transportedMask_measurable (M : Sphere ≃ᵐ Sphere) {m₀ : Sphere × Sphere → ℝ}
    (hm : Measurable m₀) : Measurable (transportedMask M m₀) :=
  hm.comp ((M.symm.measurable.comp measurable_fst).prodMk (M.symm.measurable.comp measurable_snd))

/-- An inequality for all pairs is equivalent to the two ratios on distinct points. -/
theorem chord_bounds_iff (M : Sphere → Sphere) (K : ℝ) :
    (∀ z w, K⁻¹ * dist z w ≤ dist (M z) (M w) ∧ dist (M z) (M w) ≤ K * dist z w) ↔
      ∀ z w, z ≠ w → dist (M z) (M w) / dist z w ∈ Set.Icc K⁻¹ K := by
  constructor
  · intro h z w hw
    have hp := dist_pos.mpr hw
    exact ⟨(le_div_iff₀ hp).mpr (h z w).1, (div_le_iff₀ hp).mpr (h z w).2⟩
  · intro h z w
    by_cases hw : z = w
    · simp [hw]
    have hp := dist_pos.mpr hw
    exact ⟨(le_div_iff₀ hp).mp (h z w hw).1, (div_le_iff₀ hp).mp (h z w hw).2⟩

theorem CapWeights.admissible (h : CapWeights Γ ρ c η)
    (hρ : 0 < ρ) (hc : 0 < 2 * c) (hr : 2 * c < r) (hK : 1 ≤ K)
    (hd : ∀ z w, K⁻¹ * dist z w ≤ dist (M z) (M w) ∧ dist (M z) (M w) ≤ K * dist z w) :
    Admissible ρ ((r - 2 * c) / K) (K * (r + 2 * c))
      (transportedMask M (separatedMask Γ ρ r η)) := by
  have hp := zero_lt_one.trans_le hK
  have hs : 0 < r - 2 * c := sub_pos.mpr hr
  have hcmp : (r - 2 * c) / K ≤ K * (r + 2 * c) := by
    calc
      _ ≤ r - 2 * c := div_le_self hs.le hK
      _ ≤ r + 2 * c := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by linarith) hK
  refine ⟨hρ, div_pos hs hp, hcmp,
    (transportedMask_measurable M (h.measurable_mask r)).nullMeasurable,
    .of_forall fun p => h.mask_mem r (M.symm p.1, M.symm p.2),
    .of_forall fun p => separatedMask_swap _ _ _ _ (M.symm p.1, M.symm p.2),
    .of_forall ?_, .of_forall ?_⟩
  · rintro ⟨z, w⟩ hnear
    have hlo := (hd (M.symm z) (M.symm w)).1
    rw [M.apply_symm_apply, M.apply_symm_apply] at hlo
    rw [chord_dist, div_eq_inv_mul, mul_assoc] at hnear
    exact h.mask_near (lt_of_mul_lt_mul_left (hlo.trans_lt hnear) (inv_nonneg.mpr hp.le))
  · rintro ⟨z, w⟩ hfar
    have hhi := (hd (M.symm z) (M.symm w)).2
    rw [M.apply_symm_apply, M.apply_symm_apply] at hhi
    rw [chord_dist, mul_assoc] at hfar
    exact h.mask_far (lt_of_mul_lt_mul_left (hfar.trans_le hhi) hp.le)

end Curvature.Angular
