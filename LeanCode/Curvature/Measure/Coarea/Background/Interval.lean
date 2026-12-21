import Curvature.Wave.Background.Interval
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Calculus on a closed interval

Lemma 30.4 (`st:xb-032:interval-calculus`). Both derivative hypotheses
are local at interior points, so the values chosen off the interval
do not affect the integral. The constancy argument works directly for
Banach spaces, in particular both real and complex scalars.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Curvature.Coarea

variable {a b : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f D : ℝ → F}

/-- Only the right derivative is required in the interior. -/
theorem interval_right (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hD : ContinuousOn D (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt f (D x) (Ioi x) x) :
    (∫ x in a..b, D x) = f b - f a ∧ (∫ x in b..a, D x) = f a - f b := by
  have he := Wave.right_fundamental hab hf hD.integrableOn_Icc hd
  exact ⟨he,by rw [intervalIntegral.integral_symm,he,neg_sub]⟩

theorem interval_within (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hD : ContinuousOn D (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt f (D x) (Icc a b) x) :
    (∫ x in a..b, D x) = f b - f a ∧ (∫ x in b..a, D x) = f a - f b :=
  interval_right hab hf hD fun x hx =>
    (hd x hx).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2))

theorem mean_value {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, f b - f a = (b-a) * deriv f c := by
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f hab hf hd
  exact ⟨c,hc,by rw [he,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']⟩

theorem constant_of_zero_derivative (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  have he := (interval_right hx.1 (hf.mono (Icc_subset_Icc le_rfl hx.2))
    (continuousOn_const (c := (0:F))) (fun y hy =>
      (hd y ⟨hy.1,hy.2.trans_le hx.2⟩).hasDerivWithinAt)).1
  exact sub_eq_zero.mp (by simpa using he.symm)

end Curvature.Coarea
