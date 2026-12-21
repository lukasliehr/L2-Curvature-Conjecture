import Curvature.Sharp.Fractional.Block
import Curvature.Sharp.SquareSum.Physical
import Curvature.Sharp.SquareSum.Reconstruction

/-!
# Sharp Sobolev multiplier constant

The lower square-sum comparison holds for every L² function,
including those of infinite fractional size. Use it before
asserting membership in the fractional space.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Sharp.Fractional
open Sobolev (L2Class Gradient HasWeakGradient)
open Sequence (ellTwo)
variable {s : ℝ} (C : Cutoff)

theorem square (s : ℝ) (u : L2Class 2 ℂ) :
    ellTwo (coeffs C s u) ^ 2 =
      ∑' j, ENNReal.ofReal (scale j ^ (2*s)) * ‖project C j u‖ₑ ^ 2 := by
  rw [ellTwo,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]
  refine tsum_congr fun j => ?_
  rw [coeffs,mul_pow,← ENNReal.ofReal_pow (Real.rpow_pos_of_pos (scale_pos j) _).le,
    sq (scale j ^ s),← Real.rpow_add (scale_pos j),two_mul]

theorem upper (hs : s ∈ Ioo (0:ℝ) 1) (u : L2Class 2 ℂ) :
    ellTwo (coeffs C s u) ≤
      ENNReal.ofReal ((14:ℝ)^s) * hSize s (𝓕 u : L2Class 2 ℂ) := by
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,square,mul_pow,← ENNReal.ofReal_pow (by positivity),
    sq ((14:ℝ)^s),← Real.rpow_add (by norm_num),← two_mul]
  simpa only [abs_of_pos hs.1] using (project_square_sum C s u).2

theorem lower (hs : s ∈ Ioo (0:ℝ) 1) (u : L2Class 2 ℂ) :
    hSize s (𝓕 u : L2Class 2 ℂ) ≤
      ENNReal.ofReal (√2 * (14:ℝ)^s) * ellTwo (coeffs C s u) := by
  have he : (√2 * (14:ℝ)^s)^2 * (1/2 * (14:ℝ)^(-2*|s|)) = 1 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),abs_of_pos hs.1,
      sq ((14:ℝ)^s),← Real.rpow_add (by norm_num),← two_mul,neg_mul,
      Real.rpow_neg (by norm_num)]
    field_simp
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,mul_pow,square]
  refine le_trans ?_ (mul_le_mul_right (project_square_sum C s u).1 (ENNReal.ofReal (√2 * (14:ℝ)^s)^2))
  rw [← mul_assoc,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (sq_nonneg _),he,
    ENNReal.ofReal_one,one_mul]

def cost (s : ℝ) := √2 * (14:ℝ)^(2*s) * kernelConstant 1 ^ 2 * mass s

theorem cost_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < cost s := by
  have hh := kernelConstant_pos 1
  have hm := mass_pos hs
  unfold cost
  positivity

include C in
theorem size_bound (hs : s ∈ Ioo (0:ℝ) 1)
    {m : X → ℂ} {g : X → Gradient 2 ℂ} (hm : MemLp m ⊤ volume)
    (hg : MemLp g 2 volume) (hw : HasWeakGradient ⊤ m g)
    {u w : L2Class 2 ℂ} (he : ⇑w =ᵐ[volume] fun x => m x * u x) :
    hSize s (𝓕 w : L2Class 2 ℂ) ≤ ENNReal.ofReal (cost s) *
      (eLpNorm m ⊤ volume + eLpNorm g 2 volume) * hSize s (𝓕 u : L2Class 2 ℂ) := by
  have hh := output C hm hg hw hs (project_hasSum C u) he
  refine (lower C hs w).trans ((mul_le_mul_right
    (hh.trans (mul_le_mul_right (upper C hs u) _)) _).trans_eq ?_)
  rw [cost,two_mul,Real.rpow_add (by norm_num),coeff]
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ √(2:ℝ)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (14:ℝ)^s),
    ENNReal.ofReal_mul (by positivity : 0 ≤ √(2:ℝ) * ((14:ℝ)^s * (14:ℝ)^s)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ √(2:ℝ) * ((14:ℝ)^s * (14:ℝ)^s) * kernelConstant 1 ^ 2)]
  ring

end Curvature.Sharp.Fractional
