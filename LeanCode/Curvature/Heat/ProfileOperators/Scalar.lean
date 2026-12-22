import Curvature.Heat.Profile

/-!
# Scalar bounds for compact heat profiles

Lemma 22.23 (`st:heat-b:profile-operators`). The profile can change
sign, so bounds use its absolute mass. The support window supplies
the constants one and two in the exponential and difference bounds.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace Curvature.Heat.Profile

variable {N : ℕ} {n ρ : ℝ → ℝ} {a z B : ℝ}

theorem mass_nonneg (ρ : ℝ → ℝ) : 0 ≤ mass ρ :=
  integral_nonneg fun _ => abs_nonneg _

/-- Only the values of the multiplier on the actual support matter. -/
theorem supported (h : Profile ρ) (f : ℝ → ℝ) (hb : ∀ s ∈ tsupport ρ, |f s| ≤ B) :
    |∫ s in Time, ρ s * f s| ≤ mass ρ * B := by
  rw [← Real.norm_eq_abs,mass,← integral_mul_const]
  refine norm_integral_le_of_norm_le (h.absolute.mul_const B) (.of_forall fun s => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  by_cases hs : s ∈ tsupport ρ
  · exact mul_le_mul_of_nonneg_left (hb _ hs) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hs,abs_zero,zero_mul,zero_mul]

theorem transform_decay (h : Profile ρ) (hz : 0 ≤ z) :
    |transform ρ z| ≤ mass ρ * Real.exp (-(start ρ*z)) := by
  by_cases hn : ρ = 0
  · simp [hn,transform,mass]
  refine supported h (fun s => Real.exp (-(s*z))) fun s hs => ?_
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_right ((h.least hn).2 hs) hz)

theorem low_zero (h : Moments N n) : low n 0 = 1 := by
  simpa [low,transform] using h.total

theorem high_zero (n : ℝ → ℝ) : high n 0 = 0 := by simp [high]

theorem mass_one_le (h : Moments N n) : 1 ≤ mass n := by
  have he := transform_decay h.profile (le_refl (0:ℝ))
  change |low n 0| ≤ _ at he
  simpa [low_zero h] using he

theorem low_exp (h : Moments N n) (hz : 0 ≤ z) :
    |low n z| ≤ mass n * Real.exp (-z) := by
  refine supported h.profile (fun s => Real.exp (-(s*z))) fun s hs => ?_
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact neg_le_neg (le_mul_of_one_le_left hz (h.support hs).1.le)

theorem one_sub_exp (ha : 0 ≤ a) : 0 ≤ 1 - Real.exp (-a) ∧ 1 - Real.exp (-a) ≤ a :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)),
    by linarith only [Real.one_sub_le_exp_neg a]⟩

theorem low_difference (h : Moments N n) (hz : 0 ≤ z) :
    |low n z - 1| ≤ 2 * mass n * z := by
  have he : low n z - 1 = ∫ s in Time, n s * (Real.exp (-(s*z)) - 1) := by
    simp only [mul_sub,mul_one]
    rw [integral_sub (h.profile.transform_integrable hz) h.profile.integrable,h.total]
    rfl
  rw [he,show 2 * mass n * z = mass n * (2*z) by ring]
  refine supported h.profile _ fun s hs => ?_
  obtain ⟨hs₁,hs₂⟩ := h.support hs
  obtain ⟨hp,hu⟩ := one_sub_exp (mul_nonneg (zero_le_one.trans hs₁.le) hz)
  rw [abs_sub_comm,abs_of_nonneg hp]
  exact hu.trans (mul_le_mul_of_nonneg_right hs₂.le hz)

theorem high_exp (h : Moments N n) (hz : 0 ≤ z) :
    |high n z| ≤ 2 * mass n * Real.exp (-z) := by
  have he : Real.exp (-(4*z)) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)
  refine (abs_sub _ _).trans ((add_le_add (low_exp h hz)
    ((low_exp h (show 0 ≤ 4*z by positivity)).trans
      (mul_le_mul_of_nonneg_left he (mass_nonneg _)))).trans_eq ?_)
  ring

theorem high_integral (h : Moments N n) (hz : 0 ≤ z) :
    high n z = ∫ s in Time, n s * (Real.exp (-(s*z)) - Real.exp (-(s*(4*z)))) := by
  simp only [mul_sub]
  rw [integral_sub (h.profile.transform_integrable hz)
    (h.profile.transform_integrable (show 0 ≤ 4*z by positivity))]
  rfl

theorem high_linear (h : Moments N n) (hz : 0 ≤ z) :
    |high n z| ≤ 6 * mass n * z := by
  rw [high_integral h hz,show 6 * mass n * z = mass n * (6*z) by ring]
  refine supported h.profile _ fun s hs => ?_
  obtain ⟨hs₁,hs₂⟩ := h.support hs
  have hs₀ := zero_le_one.trans hs₁.le
  have hd : -(s*(4*z)) = -(s*z) + -(3*s*z) := by ring
  obtain ⟨hp,hu⟩ := one_sub_exp (show 0 ≤ 3*s*z by positivity)
  rw [hd, Real.exp_add, ← mul_one_sub, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hp)]
  exact (mul_le_of_le_one_left hp (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hs₀ hz)))).trans
      (hu.trans (mul_le_mul_of_nonneg_right (by linarith) hz))

end Curvature.Heat.Profile
