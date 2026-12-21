import Curvature.Sharp.Sobolev.Basic
import Curvature.Sharp.Background.Polar

/-!
# The exact low-frequency radial integral

Square the inverse power of 2π times the frequency norm and
integrate on the disk of frequency radius R. The value at the
origin does not affect the polar integral.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


def low (R : ℝ) : Set X := {ξ | radius ξ ≤ R}

theorem measurable_low (R : ℝ) : MeasurableSet (low R) :=
  measurableSet_le continuous_radius.measurable measurable_const

def reciprocal (s R : ℝ) := (low R).indicator (fun ξ => radius ξ ^ (-s))

theorem reciprocal_measurable (s R : ℝ) : Measurable (reciprocal s R) :=
  (continuous_radius.measurable.pow_const _).indicator (measurable_low R)

variable {R : ℝ}

private theorem normalize (hs : s ∈ Ioo (0:ℝ) 1) (hR : 0 < R) :
    2*π * ((2*π) ^ (-(2*s)) * ((R/(2*π)) ^ (2*(1-s)) / (2*(1-s)))) =
      (D s * R ^ (1-s))^2 := by
  have h := sub_pos.mpr hs.2
  have hh : (2*π) ^ (-(2*s)) / (2*π) ^ (2*(1-s)) = ((2*π)^2)⁻¹ := by
    rw [← Real.rpow_sub (by positivity),show -(2*s)-2*(1-s) = -(2:ℝ) by ring,
      Real.rpow_neg (by positivity),Real.rpow_two]
  have hD : D s ^ 2 = 1/(4*π*(1-s)) := by
    rw [D,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [Real.div_rpow hR.le (by positivity),mul_pow,hD,← Real.rpow_two (R^(1-s)),
    ← Real.rpow_mul hR.le,mul_comm (1-s) 2]
  calc
    _ = (2*π) * ((2*π) ^ (-(2*s)) / (2*π) ^ (2*(1-s))) * R^(2*(1-s)) / (2*(1-s)) := by ring
    _ = _ := by rw [hh]; field_simp; ring

theorem reciprocal_norm (hs : s ∈ Ioo (0:ℝ) 1) (hR : 0 < R) :
    eLpNorm (reciprocal s R) 2 volume = ENNReal.ofReal (D s * R ^ (1-s)) := by
  let f (r : ℝ) := if 2*π*r ≤ R then ENNReal.ofReal ((2*π*r)^(-(2*s))) else 0
  have hD := D_pos hs
  have hr := sub_pos.mpr hs.2
  have hm : Measurable f := by unfold f; apply Measurable.ite <;> measurability
  have he (ξ : X) : ‖reciprocal s R ξ‖ₑ ^ 2 = f ‖ξ‖ := by
    have hh := radius_nonneg ξ
    by_cases h : radius ξ ≤ R
    · rw [reciprocal,indicator_of_mem (show ξ ∈ low R from h) _,← ofReal_norm,
        Real.norm_of_nonneg (Real.rpow_nonneg hh _),← ENNReal.ofReal_pow (by positivity),
        ← Real.rpow_two,← Real.rpow_mul hh,show -s*2 = -(2*s) by ring]
      exact (if_pos h).symm
    · rw [reciprocal,indicator_of_notMem (show ξ ∉ low R from h),enorm_zero,
        zero_pow (by decide : 2 ≠ 0)]
      exact (if_neg h).symm
  have hsplit : (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * f r) =
      ENNReal.ofReal ((2*π)^(-(2*s))) *
        (∫⁻ r in Ioc 0 (R/(2*π)), ENNReal.ofReal (r^(2*(1-s)-1))) := by
    rw [← Ioi_inter_Iic,inter_comm,← setLIntegral_indicator measurableSet_Iic,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr'
    have h : 0 < r := hr'
    have hiff : 2*π*r ≤ R ↔ r ≤ R/(2*π) := by
      rw [le_div_iff₀ (by positivity),mul_comm r]
    by_cases hx : 2*π*r ≤ R
    · rw [indicator_of_mem (show r ∈ Iic _ from hiff.mp hx),show f r = _ from if_pos hx,
        ← ENNReal.ofReal_mul h.le,← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow (by positivity) h.le,show 2*(1-s)-1 = 1 + -(2*s) by ring,
        Real.rpow_add h,Real.rpow_one,mul_left_comm]
    · rw [indicator_of_notMem (show r ∉ Iic _ from mt hiff.mpr hx),
        show f r = 0 from if_neg hx,mul_zero,mul_zero]
  apply ENNReal.rpow_left_injective (by norm_num : (2:ℝ) ≠ 0)
  simp only [ENNReal.rpow_two]
  rw [norm_two,← ENNReal.ofReal_pow (by positivity)]
  simp_rw [he]
  rw [Sharp.polar hm,hsplit,(power_integral_endpoints
    (by positivity : 0 < 2*(1-s)) (by positivity : 0 ≤ R/(2*π))).1,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),normalize hs hR]

end Curvature.Sharp.PlaneSobolev
