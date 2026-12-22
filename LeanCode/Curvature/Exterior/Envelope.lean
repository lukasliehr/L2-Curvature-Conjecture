import Curvature.Analysis.Sequence

/-!
# The enlarged exterior envelope

Lemma 70.20, `st:fd094-1:envelope`. The hypothesis controls the finite
partial sums, so it remains meaningful before summability is known.
-/

open scoped ENNReal Real
noncomputable section

namespace Curvature.Exterior

def enlargedEnvelope (η : ℝ) (e : ℕ → ℝ) (j : ℕ) : ℝ :=
  e j + η ^ 2 * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ))

variable {K η : ℝ} {e : ℕ → ℝ}

theorem enlargedEnvelope_nonneg (he : ∀ j, 0 ≤ e j) (j : ℕ) :
    0 ≤ enlargedEnvelope η e j :=
  add_nonneg (he j) (by positivity)

/-- The pointwise input bound used in the coefficient estimates. -/
theorem envelope_entry_le (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hs : ∀ N, ∑ j ∈ Finset.range N, e j ^ 2 ≤ (K * η) ^ 2) (j : ℕ) :
    |e j| ≤ K * η := by
  refine abs_le_of_sq_le_sq (le_trans ?_ (hs (j + 1))) (mul_nonneg hK hη)
  exact Finset.single_le_sum (f := fun i => e i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_self j))

theorem envelope_sum_le (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hs : ∀ N, ∑ j ∈ Finset.range N, e j ^ 2 ≤ (K * η) ^ 2) (N : ℕ) :
    ∑ j ∈ Finset.range N, enlargedEnvelope η e j ^ 2 ≤ (K * η + √2 * η ^ 2) ^ 2 := by
  let d := fun j : ℕ => ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ))
  have dsq (j : ℕ) : d j ^ 2 = (1 / 2 : ℝ) ^ j := by
    unfold d
    rw [Real.rpow_neg_eq_inv_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (by positivity), one_div, inv_pow]
  have hd : ∑ j ∈ Finset.range N, d j ^ 2 ≤ 2 := by
    simp_rw [dsq]
    exact sum_geometric_two_le N
  have hcross : ∑ j ∈ Finset.range N, e j * d j ≤ K * η * √2 := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    exact mul_le_mul ((Real.sqrt_le_sqrt (hs N)).trans_eq (Real.sqrt_sq (by positivity)))
      (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _) (by positivity)
  calc
    _ = (∑ j ∈ Finset.range N, e j ^ 2) + 2 * η ^ 2 * (∑ j ∈ Finset.range N, e j * d j)
        + η ^ 4 * (∑ j ∈ Finset.range N, d j ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold enlargedEnvelope
      dsimp [d]
      ring
    _ ≤ (K * η) ^ 2 + 2 * η ^ 2 * (K * η * √2) + η ^ 4 * 2 := by
      gcongr
      exact hs N
    _ = _ := by
      rw [add_sq, mul_pow (√2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring

/-- `st:fd094-1:envelope`. The norm estimate also holds for signed input
sequences. No division by the initial size is needed. -/
theorem envelope (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hs : ∀ N, ∑ j ∈ Finset.range N, e j ^ 2 ≤ (K * η) ^ 2) :
    ∃ h : Memℓp (enlargedEnvelope η e) 2,
      ‖(⟨enlargedEnvelope η e, h⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ≤ K * η + √2 * η ^ 2 := by
  have hsum := envelope_sum_le hK hη hs
  have hm : Memℓp (enlargedEnvelope η e) 2 := by
    rw [Sequence.memℓp_two_iff, Sequence.familyNorm_lt_top_iff]
    simpa only [Real.norm_eq_abs, sq_abs] using
      summable_of_sum_range_le (fun j => sq_nonneg _) hsum
  refine ⟨hm, lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_⟩
  simpa [Real.norm_eq_abs] using Real.tsum_le_of_sum_range_le (fun j => sq_nonneg _) hsum

end Curvature.Exterior
