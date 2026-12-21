import Curvature.Sharp.SquareSum.Weights

/-!
# Pointwise comparison for the extended square sum

Only the active frequencies at a point enter the finite
Cauchy–Schwarz estimate. No summability condition is imposed
on the eventual Fourier representative.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

def lowerFactor (s : ℝ) : ℝ := 1/2 * (14:ℝ) ^ (-2*|s|)
def upperFactor (s : ℝ) : ℝ := (14:ℝ) ^ (2*|s|)

theorem lowerFactor_pos (s : ℝ) : 0 < lowerFactor s := by unfold lowerFactor; positivity
theorem upperFactor_pos (s : ℝ) : 0 < upperFactor s := by unfold upperFactor; positivity

variable (C : Cutoff) (s : ℝ) (ξ : X)

theorem coefficient_bounds :
    let a := weight ξ ^ (2*s)
    let w := fun j => scale j ^ (2*s) * p C j ξ ^ 2
    lowerFactor s * a ≤ ∑' j, w j ∧ ∑' j, w j ≤ upperFactor s * a := by
  intro a w
  obtain ⟨A,_,hA⟩ := active C ξ
  have hz (j : ℕ) (hj : j ∉ A) : p C j ξ = 0 := by_contra fun h => hj ((hA j).mpr h)
  have he := p_sq_bounds C ξ
  rw [tsum_eq_sum (s := A) (fun j hj => by rw [hz j hj]; norm_num)] at he
  rw [tsum_eq_sum (s := A) (fun j hj => by simp [w,hz j hj])]
  have ha : 0 < a := Real.rpow_pos_of_pos (weight_pos ξ) _
  constructor
  · have h := mul_le_mul_of_nonneg_left he.1
      (show 0 ≤ (14:ℝ) ^ (-2*|s|) * a from by positivity)
    rw [Finset.mul_sum] at h
    refine le_trans (le_of_eq ?_) (h.trans (Finset.sum_le_sum fun j hj => ?_))
    · unfold lowerFactor
      ring
    · exact mul_le_mul_of_nonneg_right
        (core_sq_power (p_mem C ((hA j).mp hj)) s).1 (sq_nonneg _)
  · have h := mul_le_mul_of_nonneg_left he.2
      (show 0 ≤ upperFactor s * a from mul_nonneg (upperFactor_pos s).le ha.le)
    rw [Finset.mul_sum,mul_one] at h
    exact (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (core_sq_power (p_mem C ((hA j).mp hj)) s).2 (sq_nonneg _)).trans h

theorem pointwise_bounds (b : ℝ) (hb : 0 ≤ b) :
    let f := fun j => ENNReal.ofReal (scale j ^ (2*s) * p C j ξ ^ 2 * b)
    let a := ENNReal.ofReal (weight ξ ^ (2*s) * b)
    ENNReal.ofReal (lowerFactor s) * a ≤ ∑' j, f j ∧
    ∑' j, f j ≤ ENNReal.ofReal (upperFactor s) * a := by
  intro f a
  obtain ⟨hl,hu⟩ := coefficient_bounds C s ξ
  let w := fun j => scale j ^ (2*s) * p C j ξ ^ 2
  obtain ⟨A,_,hA⟩ := active C ξ
  have hz (j : ℕ) (hj : j ∉ A) : w j = 0 := by
    have hh : p C j ξ = 0 := by_contra fun h => hj ((hA j).mpr h)
    simp [w,hh]
  have hw : Summable w := summable_of_ne_finset_zero hz
  have he : ∑' j, f j = ENNReal.ofReal ((∑' j, w j) * b) := by
    rw [← tsum_mul_right,ENNReal.ofReal_tsum_of_nonneg _ (hw.mul_right _)]
    intro j
    have := scale_pos j
    unfold w
    positivity
  unfold a
  rw [he,← ENNReal.ofReal_mul (lowerFactor_pos s).le,← ENNReal.ofReal_mul (upperFactor_pos s).le,
    ← mul_assoc,← mul_assoc (upperFactor s)]
  exact ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hl hb),
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hu hb)⟩

end Curvature.Sharp
