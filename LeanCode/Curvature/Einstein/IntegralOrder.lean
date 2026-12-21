import Curvature.Einstein.Interval

/-!
# Order of closed-interval integrals

Lemma 27.64 (`st:fd029-7:integral-order`). The underlying measure is
Lebesgue measure restricted to the closed interval. No choice of values
outside the domain affects the estimates.
-/

open MeasureTheory Set

namespace Curvature.Einstein

variable {s t : ℝ} {f g : ℝ → ℝ}

theorem integral_order (hf : ContinuousOn f (Icc 0 t)) (hg : ContinuousOn g (Icc 0 t))
    (h : ∀ x ∈ Icc 0 t, f x ≤ g x) :
    (∫ x in Icc (0:ℝ) t, f x) ≤ ∫ x in Icc (0:ℝ) t, g x :=
  setIntegral_mono_on hf.integrableOn_Icc hg.integrableOn_Icc measurableSet_Icc h

theorem integral_constant (ht : 0 ≤ t) (c : ℝ) : (∫ _ in Icc (0:ℝ) t, c) = t * c := by
  rw [setIntegral_const,Real.volume_real_Icc_of_le ht,sub_zero,smul_eq_mul]

theorem integral_prefix (hts : t ≤ s) (hf : ContinuousOn f (Icc 0 s))
    (h : ∀ x ∈ Icc 0 s, 0 ≤ f x) :
    (∫ x in Icc (0:ℝ) t, f x) ≤ ∫ x in Icc (0:ℝ) s, f x :=
  setIntegral_mono_set hf.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hx => h _ hx)
    (Icc_subset_Icc_right hts).eventuallyLE

end Curvature.Einstein
