import Curvature.Heat.NonnegativeSums
import Curvature.Analysis.Sequence
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.Logic.Denumerable

/-!
# Nonnegative discrete convolution

Lemma 23.10 (`st:fm025-1:sequence-convolution`). Keep all sums in
the extended nonnegative reals. The norm bound itself proves
pointwise finiteness at each integer, without choosing representatives.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Sharp
open Sequence (ellTwo)

def convolution (c A : ℤ → ℝ≥0∞) (k : ℤ) := ∑' l, c (k-l) * A l

theorem ellTwo_count (A : ℤ → ℝ≥0∞) :
    ellTwo A = eLpNorm A 2 Measure.count := by
  rw [extended_norm_finite _ _ (by norm_num),lintegral_count]
  simp only [ellTwo,ENNReal.toReal_ofNat,ENNReal.rpow_two]

theorem ellTwo_translate (A : ℤ → ℝ≥0∞) (n : ℤ) :
    ellTwo (fun k => A (k-n)) = ellTwo A := by
  unfold ellTwo
  exact congrArg (fun a : ℝ≥0∞ => a ^ (1/2:ℝ))
    ((Equiv.subRight n).tsum_eq (fun k => A k ^ 2))

theorem convolution_le (c A : ℤ → ℝ≥0∞) :
    ellTwo (convolution c A) ≤ (∑' n, c n) * ellTwo A := by
  let e : ℕ ≃ ℤ := Classical.choice inferInstance
  let f (i : ℕ) (k : ℤ) := c (e i) * A (k - e i)
  have he : convolution c A = fun k => ∑' i, f i k := by
    funext k
    rw [convolution,← (Equiv.subLeft k).tsum_eq]
    simp only [Equiv.subLeft_apply,sub_sub_cancel]
    exact (e.tsum_eq (fun n => c n * A (k-n))).symm
  have hh (i : ℕ) : eLpNorm (f i) 2 Measure.count = c (e i) * ellTwo A := by
    unfold f
    rw [extended_norm_scale (measurable_of_countable (fun k => A (k-e i))).aemeasurable,
      ← ellTwo_count,ellTwo_translate]
  rw [ellTwo_count,he]
  refine (Heat.nonnegative_sums Measure.count (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (fun i => measurable_of_countable (f i))).2.trans_eq ?_
  simp_rw [hh]
  rw [ENNReal.tsum_mul_right,e.tsum_eq c]

theorem sequence_convolution {c A : ℤ → ℝ≥0∞} (hc : (∑' n, c n) < ⊤)
    (hA : ellTwo A < ⊤) :
    (∀ k, convolution c A k < ⊤) ∧ ellTwo (convolution c A) ≤ (∑' n, c n) * ellTwo A ∧
      ellTwo (convolution c A) < ⊤ := by
  have h := convolution_le c A
  have hf := h.trans_lt (ENNReal.mul_lt_top hc hA)
  refine ⟨fun k => ?_,h,hf⟩
  rw [ellTwo_count] at hf
  simpa only [enorm_eq_self] using
    (enorm_le_eLpNorm_count (convolution c A) k two_ne_zero).trans_lt hf

end Curvature.Sharp
