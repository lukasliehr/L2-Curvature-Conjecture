import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Dist

/-!
# Weighted square summation of shell estimates

The discrete estimate in `sc:ce-radial:first-order`. The two sides of each
row inject separately into the nonnegative indices of one geometric
series. The same row bound applies to each column, including shell zero.
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace Curvature.Extension.Radial

def shellScale (i : ℕ) : ℝ := 2 ^ i

def shellWeight (i j : ℕ) : ℝ := (Real.sqrt 2)⁻¹ ^ Nat.dist i j

theorem shellWeight_comm (i j : ℕ) : shellWeight i j = shellWeight j i := by
  rw [shellWeight, shellWeight, Nat.dist_comm]

theorem shellWeight_nonneg (i j : ℕ) : 0 ≤ shellWeight i j := by
  unfold shellWeight; positivity

private theorem ratio_lt : (Real.sqrt 2)⁻¹ < 1 := by
  apply inv_lt_one_of_one_lt₀
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem shellWeight_le (i j : ℕ) : shellWeight i j ≤ 1 :=
  pow_le_one₀ (by positivity) ratio_lt.le

def rowBound : ℝ := 2 * (1 - (Real.sqrt 2)⁻¹)⁻¹

theorem rowBound_pos : 0 < rowBound := by
  have := sub_pos.mpr ratio_lt
  unfold rowBound
  positivity

theorem row_sum (i : ℕ) (s : Finset ℕ) : ∑ j ∈ s, shellWeight i j ≤ rowBound := by
  let r := (Real.sqrt 2)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have half (t : Finset ℕ) (ht : Set.InjOn (Nat.dist i) ↑t) :
      ∑ j ∈ t, shellWeight i j ≤ (1 - r)⁻¹ := by
    have h := (summable_geometric_of_lt_one hr ratio_lt).sum_le_tsum (t.image (Nat.dist i))
      (fun _ _ => pow_nonneg hr _)
    rw [sum_image ht, tsum_geometric_of_lt_one hr ratio_lt] at h
    exact h
  rw [← sum_filter_add_sum_filter_not s (fun j => j ≤ i), rowBound, two_mul]
  apply add_le_add
  · apply half
    intro a ha b hb he
    rw [Nat.dist_eq_sub_of_le_right (mem_filter.mp ha).2,
      Nat.dist_eq_sub_of_le_right (mem_filter.mp hb).2] at he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  · apply half
    intro a ha b hb he
    have hia := lt_of_not_ge (mem_filter.mp ha).2
    have hib := lt_of_not_ge (mem_filter.mp hb).2
    rw [Nat.dist_eq_sub_of_le hia.le, Nat.dist_eq_sub_of_le hib.le] at he
    omega

variable {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : Summable (fun j => b j ^ 2))

include hs in
private theorem weighted_square (i : ℕ) :
    Summable (fun j => shellWeight i j * b j ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (shellWeight_nonneg _ _) (sq_nonneg _))
    (fun j => mul_le_of_le_one_left (sq_nonneg _) (shellWeight_le i j)) hs

include hb hs in
theorem shell_row_summable (i : ℕ) : Summable (fun j => shellWeight i j * b j) := by
  have hw : Summable (shellWeight i) := summable_of_sum_le (shellWeight_nonneg i) (row_sum i)
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (shellWeight_nonneg i j) (hb j))
    _ (hw.add (weighted_square hs i))
  intro j
  rw [← mul_one_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (b j - 1)]) (shellWeight_nonneg i j)

include hb hs in
theorem shell_row_square (i : ℕ) : (∑' j, shellWeight i j * b j) ^ 2 ≤
    rowBound * ∑' j, shellWeight i j * b j ^ 2 := by
  refine le_of_tendsto ((shell_row_summable hb hs i).tendsto_sum_tsum_nat.pow 2)
    (Eventually.of_forall fun n => ?_)
  have hw := sum_mul_sq_le_sq_mul_sq (range n) (fun j => Real.sqrt (shellWeight i j))
    (fun j => Real.sqrt (shellWeight i j) * b j)
  simp only [← mul_assoc, ← sq, Real.sq_sqrt (shellWeight_nonneg i _), mul_pow] at hw
  exact hw.trans (mul_le_mul (row_sum i _)
    ((weighted_square hs i).sum_le_tsum _ (fun j _ => mul_nonneg
      (shellWeight_nonneg i j) (sq_nonneg _)))
    (sum_nonneg fun j _ => mul_nonneg (shellWeight_nonneg i j) (sq_nonneg _)) rowBound_pos.le)

include hb hs in
theorem shell_finite_bound (s : Finset ℕ) :
    ∑ i ∈ s, (∑' j, shellWeight i j * b j) ^ 2 ≤ rowBound ^ 2 * ∑' j, b j ^ 2 := by
  refine (sum_le_sum fun i _ => shell_row_square hb hs i).trans ?_
  rw [← mul_sum, sq rowBound, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ rowBound_pos.le
  rw [← Summable.tsum_finsetSum (f := fun i j => shellWeight i j * b j ^ 2)
    (fun i _ => weighted_square hs i), ← tsum_mul_left]
  have h (j : ℕ) : ∑ i ∈ s, shellWeight i j * b j ^ 2 ≤ rowBound * b j ^ 2 := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (by simp_rw [shellWeight_comm _ j]; exact row_sum j s)
      (sq_nonneg _)
  have hc := hs.mul_left rowBound
  exact (Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ =>
    mul_nonneg (shellWeight_nonneg _ _) (sq_nonneg _)) h hc).tsum_le_tsum h hc

theorem shell_sum : ∃ C : ℝ, 0 < C ∧ ∀ (b : ℕ → ℝ), (∀ j, 0 ≤ b j) →
    Summable (fun j => b j ^ 2) →
    (∀ i, Summable (fun j => shellWeight i j * b j)) ∧
    Summable (fun i => (∑' j, shellWeight i j * b j) ^ 2) ∧
    (∑' i, (∑' j, shellWeight i j * b j) ^ 2) ≤ C * ∑' j, b j ^ 2 := by
  refine ⟨rowBound ^ 2, pow_pos rowBound_pos _, fun b hb hs =>
    ⟨shell_row_summable hb hs, ?_, ?_⟩⟩
  · exact summable_of_sum_le (fun _ => sq_nonneg _) (shell_finite_bound hb hs)
  · exact Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (shell_finite_bound hb hs)

include hb hs in
theorem shell_tendsto :
    Tendsto (fun N => ∑' i, (∑' j, if N < j then shellWeight i j * b j else 0) ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := shell_sum
  let tail (N j : ℕ) := if N < j then b j else 0
  have htail (N j : ℕ) : 0 ≤ tail N j := by unfold tail; split <;> simp [hb]
  have hle (N j : ℕ) : tail N j ^ 2 ≤ b j ^ 2 := by
    unfold tail; split <;> simp [sq_nonneg]
  have ht : Tendsto (fun N => ∑' j, tail N j ^ 2) atTop (𝓝 0) := by
    rw [← tsum_zero (α := ℝ) (β := ℕ)]
    apply tendsto_tsum_of_dominated_convergence hs
    · intro j
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop j] with N hN
      simp [tail, not_lt_of_ge hN]
    · exact Eventually.of_forall fun N j => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle N j
  have hh := ht.const_mul C
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun N => tsum_nonneg fun _ => sq_nonneg _) fun N => ?_
  have h := (hc (tail N) (htail N)
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hle N) hs)).2.2
  simpa only [tail, mul_ite, mul_zero] using h

end Curvature.Extension.Radial
