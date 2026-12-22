import Curvature.Sharp.Fractional.Sequence

/-!
# The half-power dyadic envelope sum

Lemma 23.11 (`st:sharp-a:envelope-sum-lemma`). Use the zero extension
and geometric series of the fractional sequence estimate. All three
indices range over the nonnegative integers, even though convolution
is taken on the integers.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Sharp

open Sequence (ellTwo)
open Fractional (extend extend_nat extend_neg extend_two)

def envelopeKernel (n : ℤ) := Fractional.decay (1/2) n

theorem envelopeKernel_apply (n : ℤ) :
    envelopeKernel n = ENNReal.ofReal ((2:ℝ) ^ (-|(n : ℝ)| / 2)) := by
  rw [envelopeKernel,Fractional.decay,show -(1-1/2:ℝ)*|(n:ℝ)| = -|(n:ℝ)|/2 by ring]

theorem envelopeKernel_sum :
    (∑' n, envelopeKernel n) = ENNReal.ofReal (3 + 2 * Real.sqrt 2) := by
  have hs : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hr : Fractional.ratio (1/2) = Real.sqrt 2 / 2 := by
    rw [Fractional.ratio,show (1-1/2:ℝ) = 1/2 by norm_num,
      Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow]
    have h : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    norm_num
  unfold envelopeKernel
  rw [Fractional.decay_sum hs,Fractional.mass]
  apply congrArg ENNReal.ofReal
  rw [div_eq_iff (sub_pos.mpr (Fractional.ratio_lt hs)).ne',hr]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Restricting a translated column to nonnegative indices can only decrease its mass. -/
theorem envelopeKernel_column (k : ℕ) :
    (∑' j : ℕ, envelopeKernel ((j : ℤ) - k)) ≤ ENNReal.ofReal (3 + 2 * Real.sqrt 2) := by
  rw [← envelopeKernel_sum]
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun j : ℕ => (j : ℤ) - k) (fun _ _ h => Int.ofNat_injective (sub_left_inj.mp h)) envelopeKernel

theorem convolution_extend (c : ℤ → ℝ≥0∞) (A : ℕ → ℝ≥0∞) (k : ℤ) :
    convolution c (extend A) k = ∑' l : ℕ, c (k-l) * A l := by
  rw [convolution,← tsum_nat_add_neg_add_one ENNReal.summable]
  simp only [extend_nat,extend_neg,mul_zero,add_zero]

/-- Tonelli with counting measure, without any finiteness assumption. -/
theorem envelope_sum_eq (A B : ℕ → ℝ≥0∞) :
    (∑' p : ℕ × ℕ × ℕ, envelopeKernel ((p.1 : ℤ)-p.2.1) *
      envelopeKernel ((p.1 : ℤ)-p.2.2) * A p.2.1 * B p.2.2) =
    ∑' k : ℕ, convolution envelopeKernel (extend A) k *
      convolution envelopeKernel (extend B) k := by
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro k
  rw [ENNReal.tsum_prod',convolution_extend,convolution_extend,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro l
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun m => by ac_rfl

theorem envelope_sum_le (A B : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, convolution envelopeKernel (extend A) k *
      convolution envelopeKernel (extend B) k) ≤
      (∑' n, envelopeKernel n) ^ 2 * ellTwo A * ellTwo B := by
  let a := convolution envelopeKernel (extend A)
  let b := convolution envelopeKernel (extend B)
  have hc : (∑' k : ℤ, a k * b k) ≤ ellTwo a * ellTwo b := by
    simpa only [lintegral_count,Pi.mul_apply,ENNReal.rpow_two,ellTwo] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count Real.HolderConjugate.two_two
        (measurable_of_countable a).aemeasurable (measurable_of_countable b).aemeasurable
  refine (ENNReal.tsum_comp_le_tsum_of_injective Int.ofNat_injective
    (fun k => a k * b k)).trans (hc.trans ?_)
  refine (mul_le_mul' (convolution_le envelopeKernel (extend A))
    (convolution_le envelopeKernel (extend B))).trans_eq ?_
  rw [extend_two,extend_two,pow_two]
  ac_rfl

theorem envelope_sum {A B : ℕ → ℝ≥0∞} (hA : ellTwo A < ⊤) (hB : ellTwo B < ⊤) :
    (∑' p : ℕ × ℕ × ℕ, envelopeKernel ((p.1 : ℤ)-p.2.1) *
      envelopeKernel ((p.1 : ℤ)-p.2.2) * A p.2.1 * B p.2.2) =
      (∑' k : ℕ, convolution envelopeKernel (extend A) k *
        convolution envelopeKernel (extend B) k) ∧
    (∑' k : ℕ, convolution envelopeKernel (extend A) k *
      convolution envelopeKernel (extend B) k) ≤
      (∑' n, envelopeKernel n) ^ 2 * ellTwo A * ellTwo B ∧
    (∑' n, envelopeKernel n) ^ 2 * ellTwo A * ellTwo B < ⊤ := by
  refine ⟨envelope_sum_eq A B, envelope_sum_le A B, ?_⟩
  rw [envelopeKernel_sum,pow_two]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hA) hB

end Curvature.Sharp
