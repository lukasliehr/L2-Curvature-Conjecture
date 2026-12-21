import Curvature.Weighted.Holder

/-!
# Interpolation of lower exterior factors

The fourth-power estimate in Step 3 of
`st:a3-harmonic-order:coordinates` uses a single bound for the
second and the sixth norms, with respect to the same measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Harmonic.ExteriorChart
open Weighted (size size_product_le size_enorm)

variable {Z E : Type*} [MeasurableSpace Z] {μ : Measure Z} [NormedAddCommGroup E]
    {f : Z → E}

private theorem eighth_size {p a : ℝ} (hp : 0 < p) (ha : 8*a = p) :
    size μ 8 (fun x => ‖f x‖ₑ ^ a) = eLpNorm f (ENNReal.ofReal p) μ ^ a := by
  rw [← size_enorm μ hp]
  simp only [size,← ENNReal.rpow_mul,show a*8 = p from (mul_comm _ _).trans ha]
  rw [show (1:ℝ)/p*a = 1/8 by field_simp; linarith]

theorem four_le {C : ℝ} (hf : AEStronglyMeasurable f μ)
    (h₂ : eLpNorm f 2 μ ≤ ENNReal.ofReal C) (h₆ : eLpNorm f 6 μ ≤ ENNReal.ofReal C) :
    eLpNorm f 4 μ ≤ ENNReal.ofReal C := by
  have H := size_product_le (p := 8) (q := 8) (r := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (hf.enorm.pow_const (1/4:ℝ)) (hf.enorm.pow_const (3/4:ℝ))
  have he : (fun x => ‖f x‖ₑ ^ (1/4:ℝ)) * (fun x => ‖f x‖ₑ ^ (3/4:ℝ)) =
      fun x => ‖f x‖ₑ := by
    funext x
    rw [Pi.mul_apply,← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (1/4:ℝ)+3/4 = 1 by norm_num,ENNReal.rpow_one]
  rw [he,size_enorm μ (by norm_num),eighth_size (p := 2) (by norm_num) (by norm_num),
    eighth_size (p := 6) (by norm_num) (by norm_num)] at H
  norm_num only [ENNReal.ofReal_ofNat] at H
  refine H.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h₂ (by norm_num : (0:ℝ) ≤ 1/4))
    (ENNReal.rpow_le_rpow h₆ (by norm_num : (0:ℝ) ≤ 3/4))).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/4:ℝ)+3/4 = 1 by norm_num,ENNReal.rpow_one]

end Curvature.Harmonic.ExteriorChart
