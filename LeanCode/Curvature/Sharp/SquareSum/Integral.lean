import Curvature.Sharp.Resolution.Norms
import Curvature.Sharp.SquareSum.Pointwise

/-!
# Tonelli for the plane dyadic square sum

In Lemma 23.7(c) the order of the input and the comparison order
are independent. Each block is in L², but the total and either
side of the norm comparison may be infinite.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open Fourier.ProductL2 (slice_square)

variable (C : Cutoff) {r : ℝ} (s : ℝ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem hSize_integral_sq (h : X → E) :
    hSize s h ^ 2 = ∫⁻ ξ, ENNReal.ofReal (weight ξ ^ (2*s) * ‖h ξ‖ ^ 2) := by
  rw [hSize,slice_square]
  refine lintegral_congr fun ξ => ?_
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),norm_smul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) s).le,mul_pow,
    sq (weight ξ ^ s),← Real.rpow_add (weight_pos ξ),two_mul]

theorem block_norm_sq (j : ℕ) (f : H r E) :
    ‖block C j f‖ₑ ^ 2 = ∫⁻ ξ, ENNReal.ofReal (p C j ξ ^ 2 * ‖f.frequency ξ‖ ^ 2) := by
  rw [block_norm,slice_square]
  refine lintegral_congr fun ξ => ?_
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),norm_smul,
    Real.norm_of_nonneg (p_range C j ξ).1,mul_pow]

def squareSum (f : H r E) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (scale j ^ (2*s)) * ‖block C j f‖ₑ ^ 2

theorem squareSum_integral (f : H r E) :
    squareSum C s f =
      ∫⁻ ξ, ∑' j, ENNReal.ofReal (scale j ^ (2*s) * p C j ξ ^ 2 * ‖f.frequency ξ‖ ^ 2) := by
  have hm (j : ℕ) : AEMeasurable (fun ξ =>
      ENNReal.ofReal (scale j ^ (2*s) * p C j ξ ^ 2 * ‖f.frequency ξ‖ ^ 2)) volume :=
    ((aemeasurable_const.mul ((p_smooth C j).continuous.measurable.aemeasurable.pow_const (2:ℕ))).mul
      (f.measurable_frequency.norm.aemeasurable.pow_const (2:ℕ))).ennreal_ofReal
  rw [squareSum,lintegral_tsum hm]
  refine tsum_congr fun j => ?_
  rw [block_norm_sq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [mul_assoc,ENNReal.ofReal_mul (Real.rpow_pos_of_pos (scale_pos j) _).le]

theorem square_sum (f : H r E) :
    ENNReal.ofReal (1/2 * (14:ℝ) ^ (-2*|s|)) * hSize s f.frequency ^ 2 ≤ squareSum C s f ∧
    squareSum C s f ≤ ENNReal.ofReal ((14:ℝ) ^ (2*|s|)) * hSize s f.frequency ^ 2 := by
  rw [squareSum_integral,hSize_integral_sq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ⟨lintegral_mono fun ξ => (pointwise_bounds C s ξ _ (sq_nonneg ‖f.frequency ξ‖)).1,
    lintegral_mono fun ξ => (pointwise_bounds C s ξ _ (sq_nonneg ‖f.frequency ξ‖)).2⟩

theorem square_sum_order (f : H s E) :
    ENNReal.ofReal (1/2 * (14:ℝ) ^ (-2*|s|)) * ‖f‖ₑ ^ 2 ≤ squareSum C s f ∧
    squareSum C s f ≤ ENNReal.ofReal ((14:ℝ) ^ (2*|s|)) * ‖f‖ₑ ^ 2 := by
  simpa only [hSize_frequency] using square_sum C s f

end Curvature.Sharp
