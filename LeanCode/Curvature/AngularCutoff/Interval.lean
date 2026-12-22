import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interval bounds from a continuous derivative

Lemma `st:xb-139:interval`. The derivative is needed only at interior points.
Its norm attains a maximum on the closed interval, which bounds the length of
the increment. The interval may be a single point.
-/

open MeasureTheory Set
noncomputable section

namespace Curvature.AngularCutoff

theorem interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x y : ℝ} (h : x ≤ y) {F G : ℝ → E} (hF : ContinuousOn F (Icc x y))
    (hG : ContinuousOn G (Icc x y)) (hd : ∀ t ∈ Ioo x y, HasDerivAt F (G t) t) :
    F y - F x = ∫ t in x..y, G t ∧ ‖F y - F x‖ ≤ ∫ t in x..y, ‖G t‖ ∧
    ∃ m ∈ Icc x y, IsMaxOn (fun t => ‖G t‖) (Icc x y) m ∧
      ∫ t in x..y, ‖G t‖ ≤ (y - x) * ‖G m‖ := by
  have hi : IntervalIntegrable G volume x y := (uIcc_of_le h ▸ hG).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h hF
    (fun t ht => (hd t ht).hasDerivWithinAt) hi
  obtain ⟨m, hm, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) hG.norm
  refine ⟨he.symm, he ▸ intervalIntegral.norm_integral_le_integral_norm h, m, hm, hM, ?_⟩
  refine (intervalIntegral.integral_mono_on h hi.norm intervalIntegrable_const
    fun t ht => hM ht).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]

end Curvature.AngularCutoff
