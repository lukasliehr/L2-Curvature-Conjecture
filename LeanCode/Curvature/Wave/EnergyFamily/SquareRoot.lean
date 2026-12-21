import Curvature.Wave.EnergyBound

/-!
# Integrated square-root estimate

For `st:fd029-1:energy-family`, use the zero-rate case of the
integrating-factor bound. The previously proved regularization allows
the energy to vanish at any time, including either endpoint.
-/

open Filter MeasureTheory Set Topology

namespace Curvature.Wave

variable {lam Λ : ℝ}

private theorem lower_energy {u E : ℝ} (hl : 0 < lam) (he : lam * u^2 ≤ 2 * E) :
    u ≤ Real.sqrt (2 / lam) * Real.sqrt E := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm]
  exact he

private theorem scale_initial {u E : ℝ} (hl : 0 < lam) (hu : 0 ≤ u) (he : 2 * E ≤ Λ * u^2) :
    Real.sqrt (2 / lam) * Real.sqrt E ≤ Real.sqrt (Λ / lam) * u := by
  rw [← Real.sqrt_mul (by positivity),div_mul_eq_mul_div]
  refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right he hl.le)).trans_eq ?_
  rw [mul_div_right_comm,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq hu]

private theorem scale_force (hl : 0 < lam) :
    Real.sqrt (2 / lam) * (1 / Real.sqrt (2 * lam)) = lam⁻¹ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,div_pow,one_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

theorem integrated_energy {E D u F : ℝ → ℝ} {T t : ℝ}
    (hl : 0 < lam) (ht : t ∈ Icc 0 T)
    (hu : 0 ≤ u 0) (hD : ContinuousOn D (Icc 0 T))
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt E (D s) (Icc 0 T) s)
    (hF : ContinuousOn F (Icc 0 T)) (hpos : ∀ s ∈ Icc 0 T, 0 ≤ F s)
    (he : ∀ s ∈ Icc 0 T, lam * u s ^ 2 ≤ 2 * E s ∧ 2 * E s ≤ Λ * u s ^ 2)
    (hr : ∀ s ∈ Icc 0 T, D s ≤ u s * F s) :
    u t ≤ Real.sqrt (Λ / lam) * u 0 + lam⁻¹ * ∫ s in (0:ℝ)..t, F s := by
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have he' (s : ℝ) (h : s ∈ Icc 0 t) : 0 ≤ E s := by
    have hh := (mul_nonneg hl.le (sq_nonneg (u s))).trans (he s (hs h)).1
    linarith
  have hd' (s) (h : s ∈ Icc 0 t) :
      D s ≤ 2 * 0 * E s + Real.sqrt (2 / lam) * F s * Real.sqrt (E s) := by
    rw [mul_zero,zero_mul,zero_add,mul_right_comm]
    exact (hr s (hs h)).trans
      (mul_le_mul_of_nonneg_right (lower_energy hl (he s (hs h)).1) (hpos s (hs h)))
  have hb := energy_bound ht.1 hl (le_refl 0) (hD.mono hs)
    (fun s h => (hd s (hs h)).mono hs) he' (hF.mono hs) (fun s h => hpos s (hs h)) hd'
  rw [zero_mul,Real.exp_zero,one_mul] at hb
  refine (lower_energy hl (he t ht).1).trans
    ((mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans ?_)
  rw [mul_add,← mul_assoc,scale_force hl]
  exact add_le_add_left (scale_initial hl hu (he 0 (left_mem_Icc.mpr (ht.1.trans ht.2))).2) _

end Curvature.Wave
