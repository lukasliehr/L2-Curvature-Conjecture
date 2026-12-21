import Curvature.Sharp.Sobolev.Basic

/-!
# Integrating the Fourier tails

For `st:sharp:sobolev`, the level estimate is numerical for
each t. Tonelli is applied only to the measurable frequency
array, without any joint choice of inverse transforms.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


def layer (s B : ℝ) (u : X → E) (t : ℝ) (ξ : X) :=
  if t < B * radius ξ ^ (1-s) then ENNReal.ofReal (t ^ (p s-2-1)) * ‖u ξ‖ₑ ^ 2 else 0

theorem layer_measurable (s B : ℝ) {u : X → E} (hu : StronglyMeasurable u) :
    Measurable (Function.uncurry (layer s B u)) := by
  apply Measurable.ite
  · exact measurableSet_lt measurable_fst
      (measurable_const.mul ((continuous_radius.measurable.comp measurable_snd).pow_const _))
  · exact (measurable_fst.pow_const _).ennreal_ofReal.mul
      ((hu.comp_measurable measurable_snd).enorm.pow_const _)
  · exact measurable_const

theorem layer_integral (hs : s ∈ Ioo (0:ℝ) 1) (hb : 0 ≤ b) (u : X → E) (ξ : X) :
    (∫⁻ t in Ioi (0 : ℝ), layer s b u t ξ) =
      ENNReal.ofReal (b ^ (p s-2) / (p s-2)) *
        (ENNReal.ofReal (radius ξ ^ s) * ‖u ξ‖ₑ) ^ 2 := by
  have hr := radius_nonneg ξ
  have he : (fun t => layer s b u t ξ) =
      (Iio (b * radius ξ ^ (1-s))).indicator
        (fun t => ENNReal.ofReal (t ^ (p s-2-1)) * ‖u ξ‖ₑ ^ 2) := by
    funext t
    by_cases ht : t < b * radius ξ ^ (1-s) <;> simp [layer,indicator,ht]
  have hp := sub_pos.mpr (two_lt_p hs)
  rw [he,setLIntegral_indicator measurableSet_Iio,inter_comm,Ioi_inter_Iio,
    lintegral_mul_const' _ _ (by finiteness),power_integral_finite hp (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,Real.mul_rpow hb (by positivity),
    ← Real.rpow_mul hr,p_sub_mul hs,Real.rpow_mul hr,Real.rpow_two,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_div_of_pos hp,
    ENNReal.ofReal_pow (by positivity),mul_pow]
  simp only [div_eq_mul_inv]
  ring

theorem power_bound [NormedSpace ℝ E] (hs : s ∈ Ioo (0:ℝ) 1) (hb : 0 ≤ b)
    {u : X → E} (hu : StronglyMeasurable u) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ ξ, layer s b u t ξ) =
      ENNReal.ofReal (b ^ (p s-2) / (p s-2)) * eLpNorm (homogeneousWeight s u) 2 volume ^ 2 := by
  rw [lintegral_lintegral_swap (layer_measurable s b hu).aemeasurable,norm_two,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  have hr := radius_nonneg ξ
  rw [layer_integral hs hb,homogeneousWeight,enorm_smul,← ofReal_norm (radius ξ ^ s),
    Real.norm_of_nonneg (Real.rpow_nonneg hr _)]

theorem constant_power (hs : s ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ a) :
    ENNReal.ofReal (p s) * (4 * (ENNReal.ofReal ((2*D s*a) ^ (p s-2) / (p s-2)) *
      ENNReal.ofReal a ^ 2)) = (ENNReal.ofReal (C s) * ENNReal.ofReal a) ^ p s := by
  have hD := D_pos hs
  have hp := p_pos hs
  have hq := sub_pos.mpr (two_lt_p hs)
  have he : p s * (4 * ((2*D s*a) ^ (p s-2) / (p s-2) * a^2)) = (C s*a) ^ p s := by
    conv_rhs =>
      rw [C,Real.mul_rpow (by positivity) ha,Real.mul_rpow (by positivity) (by positivity),
        one_div,Real.rpow_inv_rpow (by positivity) hp.ne',← Real.rpow_mul (by positivity),← p_sub hs]
    rw [Real.mul_rpow (by positivity) ha]
    have h : a ^ (p s-2) * a ^ (2:ℕ) = a ^ p s := by
      rw [← Real.rpow_two,← Real.rpow_add_of_nonneg ha hq.le (by norm_num),sub_add_cancel]
    rw [← h]
    ring
  rw [← ENNReal.ofReal_mul (C_pos hs).le,ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg (C_pos hs).le ha) hp.le,← he,ENNReal.ofReal_mul hp.le,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow ha,ENNReal.ofReal_ofNat]

end Curvature.Sharp.PlaneSobolev
