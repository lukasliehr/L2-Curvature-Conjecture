import Curvature.Measure.Coarea.Background.Interval

/-!
# Derivative bound on an interval

For `st:xb-008:mean-value` the real function is an arbitrary total
representative on the interval. Its values outside play no role.
There is no derivative hypothesis at either attained endpoint.
-/

open Set

namespace Curvature

theorem interval_derivative_bound {J : Set ℝ} (hJ : J.OrdConnected) {f : ℝ → ℝ} {Λ : ℝ}
    (hc : ContinuousOn f J) (hd : DifferentiableOn ℝ f (interior J))
    (hb : ∀ x ∈ interior J, |deriv f x| ≤ Λ) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    |f t - f s| ≤ Λ * |t - s| := by
  have H (a b : ℝ) (ha : a ∈ J) (hb' : b ∈ J) (hlt : a < b) :
      |f b - f a| ≤ Λ * |b - a| := by
    have hu := hJ.out ha hb'
    have hi := interior_maximal (Ioo_subset_Icc_self.trans hu) isOpen_Ioo
    obtain ⟨x,hx,he⟩ := Coarea.mean_value hlt (hc.mono hu) (hd.mono hi)
    rw [he,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _ (hi hx)) (abs_nonneg _)
  rcases lt_trichotomy s t with hl|rfl|hl
  · exact H _ _ hs ht hl
  · simp
  rw [abs_sub_comm (f t),abs_sub_comm t]
  exact H _ _ ht hs hl

end Curvature
