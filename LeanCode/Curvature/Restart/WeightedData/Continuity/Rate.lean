import Curvature.Restart.WeightedData.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic energy bound on a half-open time interval

The derivative is only taken from the right at zero. The same
constant works on every compact subinterval, including the case
where the scalar rate vanishes.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior.Continuity

variable {E : ℝ → ℝ} {a b C K : ℝ}

theorem growth (hb : 0 < b) (ha : b ≤ a) (hc : 0 ≤ C)
    (hn : ∀ t ∈ Ico 0 b, 0 ≤ E t)
    (h : ∀ t ∈ Ico 0 b, ∃ d : ℝ, HasDerivWithinAt E d (Ici 0) t ∧ |d| ≤ C * (1+E t))
    (hk : E 0 ≤ K) :
    let M := Real.exp (C*a) * (1+K)
    (∀ t ∈ Ico 0 b, 1 + E t ≤ M) ∧
    ∀ s ∈ Ico 0 b, ∀ t ∈ Ico 0 b, |E t - E s| ≤ C * M * |t-s| := by
  intro M
  choose! d hd hd' using h
  have hD (t) (ht : t ∈ Ico 0 b) : HasDerivWithinAt E (d t) (Ico 0 b) t :=
    (hd t ht).mono Ico_subset_Ici_self
  have hp (t) (ht : t ∈ Ico 0 b) : 0 < 1+E t := add_pos_of_pos_of_nonneg one_pos (hn t ht)
  have hl (t) (ht : t ∈ Ico 0 b) :
      HasDerivWithinAt (fun x => Real.log (1+E x)) (d t / (1+E t)) (Ico 0 b) t :=
    ((hD t ht).const_add 1).log (hp t ht).ne'
  have hu (t) (ht : t ∈ Ico 0 b) : ‖d t / (1+E t)‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (hp t ht),div_le_iff₀ (hp t ht)]
    exact hd' t ht
  have h₀ : (0:ℝ) ∈ Ico 0 b := ⟨le_rfl,hb⟩
  have hm (t) (ht : t ∈ Ico 0 b) : 1+E t ≤ M := by
    have hh := (convex_Ico 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le hl hu h₀ ht
    rw [sub_zero,Real.norm_of_nonneg ht.1] at hh
    have he := sub_le_iff_le_add.mp ((Real.le_norm_self _).trans
      (hh.trans (mul_le_mul_of_nonneg_left (ht.2.le.trans ha) hc)))
    have he' := Real.exp_le_exp.mpr he
    rw [Real.exp_log (hp t ht),Real.exp_add,Real.exp_log (hp 0 h₀)] at he'
    exact he'.trans (mul_le_mul_of_nonneg_left (by linarith : 1+E 0 ≤ 1+K)
      (Real.exp_pos _).le)
  refine ⟨hm,fun s hs t ht => ?_⟩
  have h₁ (u) (hu : u ∈ Ico 0 b) : ‖d u‖ ≤ C * M := by
    rw [Real.norm_eq_abs]
    exact (hd' u hu).trans (mul_le_mul_of_nonneg_left (hm u hu) hc)
  simpa only [Real.norm_eq_abs] using
    (convex_Ico 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le hD h₁ hs ht

end Curvature.Restart.Exterior.Continuity
