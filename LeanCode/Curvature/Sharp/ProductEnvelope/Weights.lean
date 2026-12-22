import Curvature.Sharp.ProductEnvelope.Localized
import Curvature.Sharp.Fractional.Comparison
import Curvature.Sharp.SquareSum

/-!
# The two weighted factors in the product sum

Allow both Sobolev orders to vary between 1/2 and 1. Half of the
excess order on each factor is available at the output, leaving
at least quarter-power decay in each frequency difference.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.ProductEnvelope
open Fractional (coeffs decay extend mass)
open Sequence (ellTwo)
open Sobolev (L2Class Hs)

variable {a b r : ℝ} (C : Cutoff)

abbrev quarter := decay (3/4)

theorem weight (ha : a ∈ Icc (1/2:ℝ) 1) (k l : ℕ) :
    ENNReal.ofReal (scale k ^ ((a-1/2)/2)) * envelopeKernel ((k:ℤ)-l) *
      ENNReal.ofReal (scale l ^ (1/2:ℝ)) ≤ quarter ((k:ℤ)-l) * ENNReal.ofReal (scale l ^ a) := by
  have he (n : ℕ) (s : ℝ) : scale n ^ s = (2:ℝ)^((n:ℝ)*s) := by
    rw [scale,Real.rpow_natCast_mul (by norm_num)]
  rw [envelopeKernel_apply,quarter,decay,he,he,he,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
  push_cast
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have ht : 0 ≤ (a-1/2)/2 := by linarith [ha.1]
  have hu : (a-1/2)/2 ≤ 1/4 := by linarith [ha.2]
  nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self ((k:ℝ)-l)) ht,
    mul_le_mul_of_nonneg_left hu (abs_nonneg ((k:ℝ)-l)),mul_nonneg (Nat.cast_nonneg l) ht]

def factor (C : Cutoff) (s : ℝ) (u : Plane) (k j : ℕ) :=
  quarter ((k:ℤ)-j) * coeffs C s u j

theorem weighted (ha : a ∈ Icc (1/2:ℝ) 1) (hb : b ∈ Icc (1/2:ℝ) 1)
    (hr : r = (a-1/2)/2 + (b-1/2)/2) (v w : Plane) (k l m : ℕ) :
    ENNReal.ofReal (scale k ^ r) *
      ‖block C k (l1 ℂ (multiply (project C l v) (project C m w)))‖ₑ ≤
      ENNReal.ofReal (constant 1) * factor C a v k l * factor C b w k m := by
  have h := localized C le_rfl (project_localized C l v) (project_localized C m w) k
  rw [hr,Real.rpow_add (scale_pos k),ENNReal.ofReal_mul
    (Real.rpow_pos_of_pos (scale_pos k) _).le]
  refine (mul_le_mul_right h _).trans ?_
  unfold factor coeffs
  refine (le_trans ?_ (mul_le_mul'
    (mul_le_mul_right (mul_le_mul_left (weight ha k l) ‖project C l v‖ₑ)
      (ENNReal.ofReal (constant 1))) (mul_le_mul_left (weight hb k m) ‖project C m w‖ₑ))).trans_eq ?_
  · exact le_of_eq (by ring)
  · ring

theorem square_upper (ha : 0 ≤ a) (v : Plane) :
    ellTwo (coeffs C a v) ≤ ENNReal.ofReal ((14:ℝ)^a) * hSize a (𝓕 v : Plane) := by
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,Fractional.square,mul_pow,
    ← ENNReal.ofReal_pow (by positivity),sq ((14:ℝ)^a),← Real.rpow_add (by norm_num),← two_mul]
  simpa only [abs_of_nonneg ha] using (project_square_sum C a v).2

theorem sum_two (A B : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, (∑' l : ℕ, quarter ((k:ℤ)-l) * A l) *
        (∑' m : ℕ, quarter ((k:ℤ)-m) * B m)) ≤
      ENNReal.ofReal (mass (3/4)) ^ 2 * ellTwo A * ellTwo B := by
  have h := Fractional.decay_sum (by constructor <;> norm_num : (3/4:ℝ) ∈ Ioo (0:ℝ) 1)
  have hc : (∑' k : ℤ, convolution quarter (extend A) k * convolution quarter (extend B) k) ≤
      ellTwo (convolution quarter (extend A)) * ellTwo (convolution quarter (extend B)) := by
    simpa only [lintegral_count,Pi.mul_apply,ENNReal.rpow_two,ellTwo] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count Real.HolderConjugate.two_two
        (measurable_of_countable (convolution quarter (extend A))).aemeasurable
        (measurable_of_countable (convolution quarter (extend B))).aemeasurable
  simp_rw [← convolution_extend]
  refine (ENNReal.tsum_comp_le_tsum_of_injective Int.ofNat_injective
    (fun k => convolution quarter (extend A) k * convolution quarter (extend B) k)).trans
      (hc.trans ?_)
  refine (mul_le_mul' (convolution_le quarter (extend A))
    (convolution_le quarter (extend B))).trans_eq ?_
  rw [Fractional.extend_two,Fractional.extend_two,quarter,h,pow_two]
  ac_rfl

end Curvature.Sharp.ProductEnvelope
