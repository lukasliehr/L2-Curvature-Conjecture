import Curvature.Extension.Classical.Final.Source.Patch
import Curvature.Measure.Dilation

/-!
# Norms of the rescaled source

A three-dimensional dilation contributes the inverse cube of its
scale. The two powers multiplying the source therefore give a factor
of the inverse radius for L¹ and of the radius for the squared L²
norm. On the fixed shell the extra spatial weight recovers the same
inverse radius in L² as in L¹.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical.Final

variable {f : X → SourceValue} {R : ℝ}

theorem measurable_rescale (hR : 0 < R) (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (rescaleSource R f) volume := by
  have he := dilation_preserving volume (0 : X) hR
  have hm := (hf.smul_measure _).comp_measurePreserving he
  have h : (fun x => f (R • x)) = f ∘ dilationEquiv (0 : X) hR := by
    funext x
    change f _ = f (0 + _)
    rw [zero_add]
  exact ((show AEStronglyMeasurable (fun x => f (R • x)) volume by rw [h]; exact hm)).const_smul (R ^ 2)

private theorem scale_integral (hR : 0 < R) (S : Set X) (g : X → ℝ≥0∞) :
    (∫⁻ y in S, g (R • y)) = ENNReal.ofReal ((R^3)⁻¹) *
      ∫⁻ x in dilationEquiv (0 : X) hR '' S, g x := by
  have h := scaled_lintegral (dilation_preserving volume (0 : X) hR) S g
  have he (x : X) : dilationEquiv (0 : X) hR x = R • x := zero_add _
  simpa only [he, show Module.finrank ℝ X = 3 from finrank_euclideanSpace_fin] using h

theorem rescale_one (hR : 0 < R) (f : X → SourceValue) :
    eLpNorm (rescaleSource R f) 1 volume = ENNReal.ofReal (R⁻¹) * eLpNorm f 1 volume := by
  have he := scale_integral hR univ (fun x => ‖f x‖ₑ)
  rw [Measure.restrict_univ, Set.image_univ,
    (dilationEquiv (0 : X) hR).surjective.range_eq, Measure.restrict_univ] at he
  change eLpNorm ((R ^ 2) • (fun x => f (R • x))) 1 volume = _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (sq_nonneg _), eLpNorm_one_eq_lintegral_enorm,
    he, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), show R ^ 2 * (R ^ 3)⁻¹ = R⁻¹ by
      field_simp, eLpNorm_one_eq_lintegral_enorm]

private theorem two_squared (f : X → SourceValue) (S : Set X) :
    eLpNorm f 2 (volume.restrict S) ^ 2 = ∫⁻ x in S, ‖f x‖ₑ ^ 2 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (μ := volume.restrict S) (f := f)
    (p := 2) two_ne_zero

theorem rescale_two_squared (hR : 0 < R) (f : X → SourceValue) (S : Set X) :
    eLpNorm (rescaleSource R f) 2 (volume.restrict S) ^ 2 = ENNReal.ofReal R *
      eLpNorm f 2 (volume.restrict (dilationEquiv (0 : X) hR '' S)) ^ 2 := by
  change eLpNorm ((R ^ 2) • (fun x => f (R • x))) 2 (volume.restrict S) ^ 2 = _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (sq_nonneg _), mul_pow,
    ← ENNReal.ofReal_pow (sq_nonneg _), two_squared, two_squared,
    scale_integral hR S (fun x => ‖f x‖ₑ ^ 2), ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    show (R ^ 2) ^ 2 * (R ^ 3)⁻¹ = R by field_simp]

theorem rescale_two (hR : 0 < R) (f : X → SourceValue) (S : Set X) :
    eLpNorm (rescaleSource R f) 2 (volume.restrict S) = ENNReal.ofReal (Real.sqrt R) *
      eLpNorm f 2 (volume.restrict (dilationEquiv (0 : X) hR '' S)) := by
  apply ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)
  dsimp only
  rw [ENNReal.rpow_two, ENNReal.rpow_two, rescale_two_squared hR, mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hR.le]

def shellFactor : ℝ := (3:ℝ) ^ (3/2:ℝ)

theorem shellFactor_ge : 1 ≤ shellFactor := Real.one_le_rpow (by norm_num) (by norm_num)

private theorem cancel_scale (hR : 0 < R) :
    Real.sqrt R * ((3 / R) ^ (3/2:ℝ)) = shellFactor / R := by
  rw [Real.sqrt_eq_rpow, Real.div_rpow (by norm_num) hR.le, shellFactor,
    show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add hR, Real.rpow_one]
  have h := Real.rpow_pos_of_pos hR (1/2)
  field_simp

theorem shell_norm (hR : 0 < R) (f : X → SourceValue) :
    eLpNorm (rescaleSource R f) 2 (volume.restrict (shellG : Set X)) ≤
      ENNReal.ofReal (shellFactor / R) * eLpNorm (boost f) 2 volume := by
  let S := dilationEquiv (0 : X) hR '' (shellG : Set X)
  have hs : MeasurableSet S := (dilationEquiv (0 : X) hR).measurableSet_image.mpr
    shellG.isOpen.measurableSet
  have hp (x : X) (hx : x ∈ S) : R / 3 ≤ p x := by
    obtain ⟨y, hy, rfl⟩ := hx
    change R / 3 ≤ 1 + ‖0 + R • y‖
    rw [zero_add, norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith [show 1/3 < ‖y‖ from hy.1]
  have hb : eLpNorm f 2 (volume.restrict S) ≤
      ENNReal.ofReal ((3/R) ^ (3/2:ℝ)) * eLpNorm (boost f) 2 volume := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _).trans
      (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [boost, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (p_pos x) _).le,
      ← mul_assoc, ← Real.mul_rpow (by positivity) (p_pos x).le]
    apply le_mul_of_one_le_left (norm_nonneg _)
    apply Real.one_le_rpow _ (by norm_num)
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    linarith [hp x hx]
  rw [rescale_two hR]
  refine (mul_le_mul_right hb _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), cancel_scale hR]

theorem rescale_estimate (hR : 0 < R) (f : X → SourceValue) :
    eLpNorm (rescaleSource R f) 1 volume +
      eLpNorm (rescaleSource R f) 2 (volume.restrict (shellG : Set X)) ≤
      ENNReal.ofReal (shellFactor / R) * zPlusNorm f := by
  rw [rescale_one hR, zPlusNorm, mul_add]
  have he : R⁻¹ ≤ shellFactor / R := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right shellFactor_ge hR.le
  exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal he) _) (shell_norm hR f)

end Curvature.Extension.Classical.Final
