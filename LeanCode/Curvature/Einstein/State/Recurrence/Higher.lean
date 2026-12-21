import Curvature.Einstein.State.Recurrence

/-!
# Simultaneous high-order bounds on a common time interval

For `st:fd029-3:iteration-bounds`, retain the running time in the
exponential throughout the induction. Replace it by the common end
time only after obtaining the estimate for every iterate and both
signs. Zero initial data are included.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration.Recurrence

variable {T a c : ℝ} {u : ℕ → ℝ → ℝ}

theorem growth_iterates (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : ∀ n, ContinuousOn (u n) (Icc (-T) T))
    (h₀ : ∀ t ∈ Icc (-T) T, u 0 t ≤ a)
    (he : ∀ n : ℕ, ∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ t ∈ Icc 0 T,
      u (n+1) (σ*t) ≤ a + c * ∫ r in (0:ℝ)..t, u (n+1) (σ*r) + u n (σ*r))
    (n : ℕ) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) :
    ∀ t ∈ Icc 0 T, u n (σ*t) ≤ a * Real.exp (2*c*t) := by
  induction n with
  | zero =>
    intro t ht
    exact (h₀ _ (sign_mem hσ ht)).trans (le_mul_of_one_le_right ha
      (Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg zero_le_two hc) ht.1)))
  | succ n ih =>
    exact fun _ ht => growth hc (sign_continuous hσ (hu _)) (sign_continuous hσ (hu n))
      (he n σ hσ) ih ht

theorem higher (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : ∀ n, ContinuousOn (u n) (Icc (-T) T))
    (h₀ : ∀ t ∈ Icc (-T) T, u 0 t ≤ a)
    (he : ∀ n : ℕ, ∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ t ∈ Icc 0 T,
      u (n+1) (σ*t) ≤ a + c * ∫ r in (0:ℝ)..t, u (n+1) (σ*r) + u n (σ*r)) :
    ∀ n, ∀ t ∈ Icc (-T) T, u n t ≤ a * Real.exp (2*c*T) := by
  intro n t ht
  have bound (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) (s : ℝ) (hs : s ∈ Icc 0 T) :
      u n (σ*s) ≤ a * Real.exp (2*c*T) :=
    (growth_iterates ha hc hu h₀ he n hσ s hs).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg zero_le_two hc))) ha)
  rcases le_total 0 t with hh|hh
  · simpa only [one_mul] using bound 1 (.inr rfl) t ⟨hh,ht.2⟩
  simpa only [neg_one_mul,neg_neg] using bound (-1) (.inl rfl) (-t)
    ⟨neg_nonneg.mpr hh,neg_le.mpr ht.1⟩

end Curvature.Einstein.Iteration.Recurrence
