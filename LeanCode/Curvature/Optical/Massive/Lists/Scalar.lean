import Curvature.Sharp.Lists.Blocks
import Curvature.Sharp.SquareSum.Integral

/-!
# Real and imaginary parts of a scalar Fourier class

The weighted parallelogram identity is integrated with nonnegative
extended values. Conjugation preserves this weight by reflection,
so no finite-order assumption is needed.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Optical.Massive.Split
open Sharp (X Cutoff hSize)
open Sobolev (L2Class weight)

abbrev Scalar := L2Class 2 ℂ

theorem parallelogram (s : ℝ) (u v : Scalar) :
    hSize s (u+v : Scalar) ^ 2 + hSize s (u-v : Scalar) ^ 2 =
      2 * (hSize s u ^ 2 + hSize s v ^ 2) := by
  have hm (w : Scalar) : AEMeasurable (fun ξ => ‖weight ξ ^ s • w ξ‖ₑ ^ 2) volume :=
    (Sobolev.weighted_measurable s (Lp.memLp w).1).enorm.pow_const _
  simp only [hSize,Fourier.ProductL2.slice_square]
  rw [← lintegral_add_left' (hm _),← lintegral_add_left' (hm _),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u v,Lp.coeFn_sub u v] with ξ ha hs
  rw [ha,hs,Pi.add_apply,Pi.sub_apply,smul_add,smul_sub]
  have he (x y : ℂ) : ‖x+y‖ₑ ^ 2 + ‖x-y‖ₑ ^ 2 = 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
    simp only [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),parallelogram_law_with_norm ℂ,
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  exact he _ _

theorem I_size (s : ℝ) (v : Scalar) : hSize s (Complex.I • v : Scalar) = hSize s v := by
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [Lp.coeFn_smul Complex.I v] with ξ h
  rw [h,Pi.smul_apply,norm_smul,norm_smul,norm_smul,Complex.norm_I,one_mul]

theorem split_sq (s : ℝ) {u x y : Scalar} (hp : u = x + Complex.I • y)
    (hm : star u = x - Complex.I • y) :
    hSize s (𝓕 u : Scalar) ^ 2 =
      hSize s (𝓕 x : Scalar) ^ 2 + hSize s (𝓕 y : Scalar) ^ 2 := by
  have hc : hSize s (𝓕 (star u) : Scalar) = hSize s (𝓕 u : Scalar) :=
    (Sharp.hSize_congr s (Sharp.fourier_star u)).trans (Sharp.hSize_reflected s _)
  let L := Lp.fourierTransformₗᵢ X ℂ
  have he : L u = L x + Complex.I • L y :=
    (congrArg L hp).trans (by rw [map_add,map_smul])
  have he' : L (star u) = L x - Complex.I • L y :=
    (congrArg L hm).trans (by rw [map_sub,map_smul])
  have h := parallelogram s (L x) (Complex.I • L y)
  rw [← he,← he',I_size] at h
  change hSize s (L (star u)) = hSize s (L u) at hc
  rw [hc,← two_mul] at h
  apply le_antisymm
  · exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp h.le
  · exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp h.ge

theorem parts_unique {x y x' y' : Scalar} (hp : x + Complex.I • y = x' + Complex.I • y')
    (hm : x - Complex.I • y = x' - Complex.I • y') : x = x' ∧ y = y' := by
  have hx : (2:ℂ) • x = (2:ℂ) • x' := by
    rw [two_smul,two_smul]
    exact (by simpa only [add_add_sub_cancel] using congrArg₂ (· + ·) hp hm)
  have he := smul_right_injective Scalar (by norm_num : (2:ℂ) ≠ 0) hx
  rw [he] at hp
  exact ⟨he,smul_right_injective Scalar Complex.I_ne_zero (add_left_cancel hp)⟩

theorem project_parts (C : Cutoff) (j : ℕ) {u x y x' y' : Scalar}
    (hp : u = x + Complex.I • y) (hm : star u = x - Complex.I • y)
    (hp' : Sharp.project C j u = x' + Complex.I • y')
    (hm' : star (Sharp.project C j u) = x' - Complex.I • y') :
    x' = Sharp.project C j x ∧ y' = Sharp.project C j y := by
  apply parts_unique
  · rw [← hp',hp,map_add,map_smul]
  · rw [← hm',← Sharp.project_star,hm,map_sub,map_smul]

end Curvature.Optical.Massive.Split
