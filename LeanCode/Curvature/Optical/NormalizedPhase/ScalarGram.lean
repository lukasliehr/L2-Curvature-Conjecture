import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar estimate for the angular Gram form

Lemma `st:fd119-1:scalar-gram`. The maximum of a nonnegative solution
of |J'| ≤ aJ controls every increment. The integral of a is at most 4h,
hence both bounds hold with the factor 6h.
-/

open MeasureTheory Set
noncomputable section
namespace Curvature.Optical.NormalizedPhase

/-- The increment over a prefix is at most the integral of the coefficient
times a bound for J. -/
theorem increment {t M : ℝ} {J D a : ℝ → ℝ} (hM : 0 ≤ M) (hb : ∀ s ∈ Icc 0 t, J s ≤ M)
    (hc : ContinuousOn J (Icc 0 t))
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt J (D s) (Icc 0 t) s)
    (hD : ContinuousOn D (Icc 0 t)) (ha : ContinuousOn a (Icc 0 t))
    (h0 : ∀ s ∈ Icc 0 t, 0 ≤ a s) (h2 : ∀ s ∈ Icc 0 t, |D s| ≤ a s * J s)
    {v : ℝ} (hv : v ∈ Icc 0 t) : |J v - J 0| ≤ M * ∫ s in (0:ℝ)..t, a s := by
  have hs : Icc 0 v ⊆ Icc 0 t := Icc_subset_Icc_right hv.2
  have hi : IntervalIntegrable a volume 0 v := (ha.mono hs).intervalIntegrable_of_Icc hv.1
  have he : ∫ s in (0:ℝ)..v, D s = J v - J 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1 (hc.mono hs)
      (fun s h => (hd s (hs (Ioo_subset_Icc_self h))).hasDerivAt
        (Icc_mem_nhds h.1 (h.2.trans_le hv.2)))
      ((hD.mono hs).intervalIntegrable_of_Icc hv.1)
  rw [← he, ← Real.norm_eq_abs]
  calc
    ‖∫ s in (0:ℝ)..v, D s‖ ≤ ∫ s in (0:ℝ)..v, M * a s := by
      refine intervalIntegral.norm_integral_le_of_norm_le hv.1 (.of_forall fun s h => ?_)
        (hi.const_mul M)
      have hs' := hs (Ioc_subset_Icc_self h)
      rw [Real.norm_eq_abs, mul_comm]
      exact (h2 s hs').trans (mul_le_mul_of_nonneg_left (hb s hs') (h0 s hs'))
    _ = M * ∫ s in (0:ℝ)..v, a s := intervalIntegral.integral_const_mul _ _
    _ ≤ M * ∫ s in (0:ℝ)..t, a s := mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2
        ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s h =>
          h0 s (Ioc_subset_Icc_self h)))
        (ha.intervalIntegrable_of_Icc (hv.1.trans hv.2))) hM

/-- Lemma `st:fd119-1:scalar-gram`. The derivative is one-sided at both
ends and no differentiability is assumed on the interval {0}. -/
theorem scalar_gram {t h R : ℝ} (ht : 0 ≤ t) (hh : h ∈ Icc (0:ℝ) (1/1000)) (hR : 0 ≤ R)
    {J D a : ℝ → ℝ} (hJ : ∀ s ∈ Icc 0 t, 0 ≤ J s) (hc : ContinuousOn J (Icc 0 t))
    (hd : 0 < t → ∀ s ∈ Icc 0 t, HasDerivWithinAt J (D s) (Icc 0 t) s)
    (hD : 0 < t → ContinuousOn D (Icc 0 t)) (ha : ContinuousOn a (Icc 0 t))
    (h0 : ∀ s ∈ Icc 0 t, 0 ≤ a s) (hi : ∫ s in (0:ℝ)..t, a s ≤ 4 * h)
    (h1 : |J 0 - R| ≤ h * R) (h2 : 0 < t → ∀ s ∈ Icc 0 t, |D s| ≤ a s * J s) :
    (1 - 6 * h) * R ≤ J t ∧ J t ≤ (1 + 6 * h) * R := by
  obtain ⟨hl,hu⟩ := abs_le.mp h1
  have hhR := mul_nonneg hh.1 hR
  rcases ht.eq_or_lt with he | ht'
  · subst he
    constructor <;> linarith
  obtain ⟨u,hu',hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc
  have H (v : ℝ) (hv : v ∈ Icc 0 t) : |J v - J 0| ≤ 4 * h * J u := by
    refine (increment (hJ u hu') hm hc (hd ht') (hD ht') ha h0 (h2 ht') hv).trans ?_
    exact (mul_le_mul_of_nonneg_left hi (hJ u hu')).trans_eq (mul_comm _ _)
  have h3 := (abs_le.mp (H u hu')).2
  have hR' : h * (h * R) ≤ 1 / 1000 * (h * R) := mul_le_mul_of_nonneg_right hh.2 hhR
  have hM : J u ≤ (1 + 6 * h) * R := by
    have hp : 0 < 1 - 4 * h := by linarith [hh.2]
    refine le_of_mul_le_mul_left (?_ : (1 - 4 * h) * J u ≤ (1 - 4 * h) * ((1 + 6 * h) * R)) hp
    nlinarith
  have ht0 : t ∈ Icc 0 t := right_mem_Icc.mpr ht
  refine ⟨?_,(hm ht0).trans hM⟩
  have h4 := (abs_le.mp (H t ht0)).1
  have h5 := mul_le_mul_of_nonneg_left hM (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hh.1)
  nlinarith

end Curvature.Optical.NormalizedPhase
