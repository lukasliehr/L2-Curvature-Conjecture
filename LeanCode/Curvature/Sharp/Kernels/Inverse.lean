import Curvature.Sharp.Kernels.Gradient

/-!
# The inverse derivative away from the zero band

The zeroth indexed operator is set to zero. At each positive
index the scalar denominator is nonzero throughout the band,
and contraction with the two derivative symbols gives the scale.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]

namespace Kernels

def inverseValue (j : ℕ) (ξ : X) (i : Fin 2) : ℂ :=
  (scale j : ℂ) / (2 * π * Complex.I * (‖ξ‖ : ℂ)^2) * ξ i

theorem inverseValue_sq {ξ : X} (hj : 0 < j) (hξ : ξ ∈ band N j) :
    ∑ i, ‖inverseValue j ξ i‖ ^ 2 ≤ kernelConstant N ^ 2 := by
  obtain ⟨hl,hu⟩ := (band_pos hj).mp hξ
  have hn : 0 < ‖ξ‖ := (mul_pos (inv_pos.mpr (scale_pos _)) (scale_pos _)).trans_le hl
  have hp := scale_pos j
  have h (i) : ‖inverseValue j ξ i‖ = scale j / (2*π*‖ξ‖^2) * |ξ i| := by
    simp [inverseValue,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos Real.pi_pos]
  simp only [h,mul_pow,sq_abs,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have he : scale j / (2*π*‖ξ‖^2) * ‖ξ‖ = scale j / (2*π*‖ξ‖) := by field_simp
  rw [he,div_le_iff₀ (by positivity)]
  have he' : ‖ξ‖ ≤ 2*π*‖ξ‖ := le_mul_of_one_le_left hn.le (by linarith [Real.pi_gt_three])
  exact (hξ.2.resolve_left hj.ne').trans (mul_le_mul (scale_le_kernelConstant N) he' hn.le
    (kernelConstant_pos N).le)

theorem inverseValue_sum {ξ : X} (hj : 0 < j) (hξ : ξ ∈ band N j) :
    ∑ i, derSymbol i ξ * inverseValue j ξ i = (scale j : ℂ) := by
  have hn : 0 < ‖ξ‖ := (mul_pos (inv_pos.mpr (scale_pos _)) (scale_pos _)).trans_le
    ((band_pos hj).mp hξ).1
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hu : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have he (i) : derSymbol i ξ * inverseValue j ξ i =
      (scale j : ℂ) / (‖ξ‖ : ℂ)^2 * (ξ i : ℂ)^2 := by
    unfold derSymbol inverseValue
    field_simp [Complex.I_ne_zero]
  simp only [he,← Finset.mul_sum,← Complex.ofReal_pow,← Complex.ofReal_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  rw [Complex.ofReal_pow,div_mul_cancel₀ _ (pow_ne_zero _ hu)]

def inverseSymbol (N j : ℕ) : VectorSymbol N j (kernelConstant N) where
  value ξ i := if 0 < j then (band N j).indicator (fun y => inverseValue j y i) ξ else 0
  measurable i := by
    split
    · exact (show Measurable (fun y => inverseValue j y i) by unfold inverseValue; fun_prop).indicator
        (band_closed N j).measurableSet
    · exact measurable_const
  outside _ h i := by simp [indicator_of_notMem h]
  nonnegative := (kernelConstant_pos _).le
  bound := by
    intro ξ
    by_cases hj : 0 < j
    · by_cases hm : ξ ∈ band N j
      · simpa only [if_pos hj,indicator_of_mem hm] using inverseValue_sq hj hm
      · simpa only [if_pos hj,indicator_of_notMem hm,norm_zero,zero_pow (OfNat.ofNat_ne_zero _),
          Finset.sum_const_zero] using sq_nonneg (kernelConstant N)
    · simpa only [if_neg hj,norm_zero,zero_pow (OfNat.ofNat_ne_zero _),Finset.sum_const_zero] using
        sq_nonneg (kernelConstant N)

end Kernels

def inverseDeriv (N j : ℕ) : L2Class 2 ℂ →L[ℂ] L2Class 2 (EuclideanSpace ℂ (Fin 2)) :=
  (Kernels.inverseSymbol N j).operator

theorem norm_inverseDeriv (N j : ℕ) :
    ‖inverseDeriv N j‖ ≤ kernelConstant N :=
  (Kernels.inverseSymbol N j).norm_operator

theorem localized_inverseDeriv (N j : ℕ) (u : L2Class 2 ℂ) :
    Localized N j (inverseDeriv N j u) := (Kernels.inverseSymbol N j).localized u

end Curvature.Sharp
