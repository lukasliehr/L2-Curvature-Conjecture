import Curvature.Weighted.ExteriorCutoff.Size
import Curvature.Weighted.Background.Volume
import Curvature.Harmonic.InteriorFirst.Dilation
import Curvature.Harmonic.Finish.Energy.Norms

/-!
# Rescaling the full exterior norm on a unit ball

For `st:fm208-1:exterior-metric`, all three terms are compared on the
same ball. The common pointwise multiplier before substitution is
`4 * r`. The change of measure then gives `4 / √r` in the L² norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.ExteriorMetric

open Extension.Ball.Density (D₁ D₂)
open Harmonic.Finish (h2 h2_sq)
open ExteriorCutoff (zero_size first_size second_size)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω U : Region} {f : X → E} {r : ℝ}

omit [NormedSpace ℝ E] in
private theorem rescale_size (hr : 0 < r)
    (hu : MapsTo (fun z : X => r • z) U Ω)
    {g v : X → E} (hb : ∀ z ∈ U, ‖v z‖ ≤ 4 * r * ‖g (r • z)‖) :
    eLpNorm v 2 (vol U) ≤ ENNReal.ofReal (4 / √r) * eLpNorm g 2 (vol Ω) := by
  have ha : ∀ᵐ z ∂vol U, ‖v z‖ ≤ 4 * r * ‖g (r • z)‖ :=
    (ae_restrict_mem U.isOpen.measurableSet).mono hb
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun z : X => g (r • z)) ha 2).trans ?_
  have he : eLpNorm (fun z : X => g (r • z)) 2 (vol U) ^ 2 ≤
      ENNReal.ofReal ((r ^ 3)⁻¹) * eLpNorm g 2 (vol Ω) ^ 2 := by
    rw [eLpNorm_two_sq, eLpNorm_two_sq, lintegral_dilate hr _ (fun x => ‖g x‖ₑ ^ 2)]
    exact mul_le_mul_right (lintegral_mono_set hu.image_subset) _
  apply le_of_sq_eNorm
  rw [mul_pow, mul_pow, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  refine (mul_le_mul_right he _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_pow, Real.sq_sqrt hr.le,
    show (4 * r) ^ 2 * (r ^ 3)⁻¹ = 4 ^ 2 / r by field_simp]

theorem ordered_sq [CompleteSpace E] (hf : ContDiffOn ℝ ∞ f Ω) :
    orderedAt weight Ω 2 (-1/2) f ^ 2 =
      ExteriorCutoff.size Ω (-1) f ^ 2 + ExteriorCutoff.size Ω 0 (D₁ f) ^ 2 + ExteriorCutoff.size Ω 1 (D₂ f) ^ 2 := by
  rw [orderedAt, one_div, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow two_ne_zero,
    Fin.sum_univ_three, ← zero_size Ω (-1) f, ← first_size hf, ← second_size hf]
  unfold ExteriorCutoff.size powWeight
  norm_num
  rfl

theorem rescale_h2 [CompleteSpace E] (hr : 0 < r)
    (hu : MapsTo (fun z : X => r • z) U Ω)
    (hw : ∀ z ∈ U, r ≤ weight (r • z) ∧ weight (r • z) ≤ 4 * r)
    (hf : ContDiffOn ℝ ∞ f Ω) :
    h2 U (fun z : X => f (r • z)) ≤
      ENNReal.ofReal (4 / √r) * orderedAt weight Ω 2 (-1/2) f := by
  have he : D₁ (fun z : X => f (r • z)) = r • (fun z : X => D₁ f (r • z)) := by
    funext z
    rw [D₁, fderiv_comp_smul]
    rfl
  apply le_of_sq_eNorm
  rw [h2_sq, he, Harmonic.InteriorFirst.second_dilation, mul_pow, ordered_sq hf,
    mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow]
  refine add_le_add (add_le_add (pow_le_pow_left₀ zero_le (rescale_size hr hu ?_) 2)
    (pow_le_pow_left₀ zero_le (rescale_size hr hu ?_) 2))
    (pow_le_pow_left₀ zero_le (rescale_size hr hu ?_) 2)
  · intro z hz
    rw [powWeight_norm, Real.rpow_neg_one, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (by rw [← div_eq_mul_inv]; exact (one_le_div (weight_pos _)).mpr (hw z hz).2)
  · intro z _
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le, powWeight_norm, Real.rpow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith : r ≤ 4 * r) (norm_nonneg _)
  · intro z hz
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), powWeight_norm,
      Real.rpow_one, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (hw z hz).1 hr.le]

end Curvature.Weighted.ExteriorMetric
