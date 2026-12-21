import Curvature.Sharp.Sobolev.Homogeneous

/-!
# The square estimate and the order-one endpoint

At p ≥ 4 use the explicit constant for order 1−2/p. At lower
exponents interpolate solely between 2 and 4, including equality
at both endpoints and the zero function.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


theorem four_exponent : p (1/2) = 4 := by norm_num [p]
theorem dual_four_exponent : q (1/2) = 4/3 := by norm_num [q]
theorem half_range : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩

theorem constant_le (hs : s ∈ Ioo (0:ℝ) 1) (hp : 4 ≤ p s) : C s ≤ 2 * √(p s) := by
  have ha := p_pos hs
  have hb := sub_pos.mpr (two_lt_p hs)
  have hc : (4*p s/(p s-2)) ^ (1 / p s) ≤ 2 := by
    have hh : 4*p s/(p s-2) ≤ 8 := (div_le_iff₀ hb).mpr (by linarith)
    refine (Real.rpow_le_rpow (by positivity) hh (by positivity)).trans ?_
    have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) hp
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) he).trans ?_
    rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (0:ℝ) < 4),← Real.rpow_mul (by norm_num)]
    norm_num
  have h₀ := sub_pos.mpr hs.2
  have hD := D_pos hs
  have hd : 2*D s ≤ √(p s) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt ha.le,D,mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),p]
    field_simp
    linarith [Real.pi_gt_three]
  have h₁ : 1 ≤ √(p s) := Real.one_le_sqrt.mpr (by linarith)
  have hh : (2 * D s)^s ≤ √(p s) :=
    (Real.rpow_le_rpow (by positivity) hd hs.1.le).trans
      ((Real.rpow_le_rpow_of_exponent_le h₁ hs.2.le).trans_eq (Real.rpow_one _))
  exact mul_le_mul hc hh (by positivity) (by norm_num)

private theorem middle {r : ℝ} (h₂ : 2 < r) (h₄ : r < 4)
    {u : X → E} (hu : AEStronglyMeasurable u volume) {A : ℝ≥0∞}
    (h₁ : eLpNorm u 2 volume ≤ A) (h₃ : eLpNorm u 4 volume ≤ A) :
    eLpNorm u (ENNReal.ofReal r) volume ≤ A := by
  have hr : 0 < r := by linarith
  let a := 4/r-1
  have ha : 0 < a := sub_pos.mpr ((one_lt_div hr).mpr h₄)
  have hb : 0 < 1-a := by
    have he : 4/r < 2 := (div_lt_iff₀ hr).mpr (by linarith)
    unfold a
    linarith
  have h : Real.HolderTriple (2/a) (4/(1-a)) r := by
    refine ⟨?_,by positivity,by positivity⟩
    rw [inv_div,inv_div]
    unfold a
    field_simp
    ring
  letI := h.ennrealOfReal
  have hα : AEStronglyMeasurable (fun x => ‖u x‖^a) volume :=
    (hu.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hβ : AEStronglyMeasurable (fun x => ‖u x‖^(1-a)) volume :=
    (hu.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have he := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (2/a))
    (q := ENNReal.ofReal (4/(1-a))) (r := ENNReal.ofReal r) hβ hα
  rw [eLpNorm_norm_rpow u ha,eLpNorm_norm_rpow u hb,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hb.ne',
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at he
  refine (eLpNorm_mono_ae_real (.of_forall fun x => ?_)).trans
    (he.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h₁ ha.le)
      (ENNReal.rpow_le_rpow h₃ hb.le)).trans_eq ?_))
  · rw [Pi.smul_apply',smul_eq_mul,← Real.rpow_add_of_nonneg (norm_nonneg _) ha.le hb.le,
      add_sub_cancel,Real.rpow_one]
  · rw [← ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le,add_sub_cancel,ENNReal.rpow_one]

variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem four (f : H (1/2) E) :
    eLpNorm ⇑(Hs.physical half_range.1.le f) 4 volume ≤ ENNReal.ofReal (C (1/2)) * ‖f‖ₑ := by
  simpa only [four_exponent,ENNReal.ofReal_ofNat] using embedding half_range f

theorem four_sq (f : H 1 E) (g : L2Class 2 (Gradient 2 E))
    (hg : HasWeakGradient ⊤ (Hs.physical zero_le_one f) g) :
    eLpNorm ⇑(Hs.physical zero_le_one f) 4 volume ^ 2 ≤
      ENNReal.ofReal (C (1/2)) ^ 2 * (‖Hs.physical zero_le_one f‖ₑ * ‖g‖ₑ) := by
  have h := homogeneous half_range f g hg
  rw [four_exponent,ENNReal.ofReal_ofNat,show 1-(1/2:ℝ) = 1/2 by norm_num] at h
  have he (x : ℝ≥0∞) : (x ^ (1/2:ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_two,one_div,ENNReal.rpow_inv_rpow (by norm_num : (2:ℝ) ≠ 0)]
  refine (pow_le_pow_left₀ zero_le h 2).trans_eq ?_
  rw [mul_pow,mul_pow,he,he]

private theorem large {r : ℝ} (hr : 4 ≤ r) (f : H 1 E) :
    eLpNorm ⇑(Hs.physical zero_le_one f) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (2*√r) * ‖f‖ₑ := by
  let s := 1-2/r
  have hr' : 0 < r := by linarith
  have hs : s ∈ Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hr').mpr (by linarith)),sub_lt_self _ (by positivity)⟩
  have h : p s = r := by
    rw [p,show 1-s = 2/r by unfold s; ring]
    field_simp
  have hh := embedding hs (Hs.lower hs.2.le f)
  rw [h] at hh
  have hp : Hs.physical hs.1.le (Hs.lower hs.2.le f) = Hs.physical zero_le_one f := by
    apply (Lp.fourierTransformₗᵢ X E).injective
    apply Lp.ext
    exact (Hs.fourier_physical hs.1.le _).trans ((Hs.frequency_lower hs.2.le f).trans
      (Hs.fourier_physical zero_le_one _).symm)
  rw [hp] at hh
  exact hh.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    ((constant_le hs (hr.trans h.ge)).trans_eq (by rw [h])))
    (enorm_le_iff_norm_le.mpr (Hs.norm_lower_le hs.2.le _)))

theorem order_one {r : ℝ} (hr : 2 ≤ r) (f : H 1 E) :
    eLpNorm ⇑(Hs.physical zero_le_one f) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (4*√r) * ‖f‖ₑ := by
  have he : 1 ≤ √r := Real.one_le_sqrt.mpr (by linarith)
  rcases le_or_gt 4 r with h|h
  · exact (large h f).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
  have h₂ : eLpNorm ⇑(Hs.physical zero_le_one f) 2 volume ≤ ENNReal.ofReal (4*√r) * ‖f‖ₑ := by
    rw [← Lp.enorm_def]
    exact (enorm_le_iff_norm_le.mpr (Hs.physical_norm_le _ _)).trans
      (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (by linarith)))
  rcases hr.eq_or_lt with rfl|hr'
  · simpa using h₂
  apply middle hr' h (Lp.memLp _).1 h₂
  have h₄ := large (le_refl 4) f
  rw [ENNReal.ofReal_ofNat] at h₄
  exact h₄.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
    rw [show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    linarith)) _)

end Curvature.Sharp.PlaneSobolev
