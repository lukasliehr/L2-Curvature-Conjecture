import Curvature.Regional.Estimate.Curl

/-!
# The trilinear constant

For `st:global-maximal:regional-estimate`, the fourth root of the
reference constant comes from the square root of the phase bound.
The second term dominates the separate remainder coefficient.
-/

open MeasureTheory
open scoped ENNReal Real
noncomputable section

namespace Curvature.Regional

def trConstant (C : ℝ) :=
  4 * √5 * √(8*π^2) * C ^ (5/4:ℝ) + pressureConstant * (1+C) * C

theorem trConstant_nonneg {C : ℝ} (hc : 1 ≤ C) : 0 ≤ trConstant C := by
  have := zero_lt_one.trans_le hc
  have := pressureConstant_nonneg
  unfold trConstant
  positivity

theorem numerical {C η : ℝ} (hc : 1 ≤ C) (hη : 0 < η) {E F M : ℝ≥0∞}
    (he : E < ⊤) (hf : F < ⊤) (hm : M < ⊤) :
    ENNReal.ofReal pressureConstant * (E ^ 2 * ENNReal.ofReal (C * η^2)) +
      curlCost C M F * ENNReal.ofReal (C * η) ≤
    ENNReal.ofReal (trConstant C * η * M.toReal * F.toReal +
      trConstant C * η^2 * E.toReal^2) := by
  have hc' := zero_lt_one.trans_le hc
  have hp := pressureConstant_nonneg
  have hr := trConstant_nonneg hc
  have h₀ : 0 ≤ 4 * √5 * √(8*π^2) * C ^ (5/4:ℝ) := by positivity
  have h₁ : pressureConstant * C ≤ trConstant C := by
    unfold trConstant
    linarith only [h₀,mul_nonneg hp (sq_nonneg C)]
  have h₂ : (2*√2*π) * √(√C) * (4*√5) * C ≤ trConstant C := by
    have hs : √(8*π^2) = 2*√2*π := by
      have hh : 8 * π^2 = (2*√2*π)^2 := by rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]; ring
      rw [hh,Real.sqrt_sq (by positivity)]
    have heq : C ^ (5/4:ℝ) = √(√C) * C := by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hc'.le,
        show (5/4:ℝ) = 1/2*(1/2)+1 by norm_num,Real.rpow_add hc',Real.rpow_one]
    rw [trConstant,hs,heq]
    exact le_add_of_le_of_nonneg (by ring_nf; exact le_rfl) (by positivity)
  have he' : ENNReal.ofReal pressureConstant * (E ^ 2 * ENNReal.ofReal (C * η^2)) ≠ ⊤ := by
    finiteness
  have hf' : curlCost C M F * ENNReal.ofReal (C * η) ≠ ⊤ := by unfold curlCost; finiteness
  rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.add_ne_top.mpr ⟨he',hf'⟩) (by positivity),
    ENNReal.toReal_add he' hf',curlCost]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity : 0 ≤ C*η^2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ C*η),ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*√2*π),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*√5),ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ η^2*E.toReal^2),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ η*M.toReal*F.toReal)]

end Curvature.Regional
