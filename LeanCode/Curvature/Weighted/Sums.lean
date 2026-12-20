import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Finite and countable sum bounds

Lemma 5.3, `st:fm005-1:sum-bounds`. The summability of the sixth powers
and mixed powers is included in the conclusion.
-/

namespace Curvature.Weighted

theorem norm_sum_sq {E : Type*} [NormedAddCommGroup E] {N : ℕ} (v : Fin N → E) :
    ‖∑ i, v i‖ ^ 2 ≤ N * ∑ i, ‖v i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1 : ℝ))
    (fun i => ‖v i‖)

theorem sequence_bounds {a b : ℕ → ℝ} (ha : Summable (fun i => a i ^ 2))
    (hb : Summable (fun i => b i ^ 2)) :
    (⨆ i, a i ^ 2) ≤ ∑' i, a i ^ 2 ∧
    Summable (fun i => a i ^ 6) ∧ (∑' i, a i ^ 6) ≤ (∑' i, a i ^ 2) ^ 3 ∧
    Summable (fun i => a i ^ 2 * b i ^ 2) ∧
    (∑' i, a i ^ 2 * b i ^ 2) ≤ (∑' i, a i ^ 2) * ∑' i, b i ^ 2 := by
  let A := ∑' i, a i ^ 2
  have h (i : ℕ) : a i ^ 2 ≤ A := ha.le_tsum i (fun _ _ => sq_nonneg _)
  have h₆ (i : ℕ) : a i ^ 6 ≤ A ^ 2 * a i ^ 2 := by
    rw [show a i ^ 6 = (a i ^ 2) ^ 2 * a i ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (h i) 2) (sq_nonneg _)
  have h₂ (i : ℕ) : a i ^ 2 * b i ^ 2 ≤ A * b i ^ 2 :=
    mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  have hs₆ := Summable.of_nonneg_of_le (fun _ => by positivity) h₆ (ha.mul_left _)
  have hs₂ := Summable.of_nonneg_of_le (fun _ => by positivity) h₂ (hb.mul_left _)
  refine ⟨ciSup_le h, hs₆, ?_, hs₂, ?_⟩
  · exact (hs₆.tsum_le_tsum h₆ (ha.mul_left _)).trans_eq (by rw [tsum_mul_left, pow_succ]; rfl)
  · exact (hs₂.tsum_le_tsum h₂ (hb.mul_left _)).trans_eq tsum_mul_left

end Curvature.Weighted
