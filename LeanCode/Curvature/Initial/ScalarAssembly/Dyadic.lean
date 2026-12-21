import Curvature.Initial.ScalarAssembly.Frequency

/-!
# Finite dyadic decomposition of a bounded-frequency class

Definition 63.3, `st:scalar-assembly:setting` (N8). The upper endpoint
of a shell belongs to the next shell. Take the final endpoint strictly
above the supporting radius so that no endpoint convention is needed
for the initial class.
-/

open Filter MeasureTheory Set
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D)

theorem shell_sum (j : ℕ) (u : Space → ℂ) (ξ : Space) :
    ∑ k ∈ Finset.range (j+1), (shell k).indicator u ξ =
      if ‖ξ‖ < 2^j then u ξ else 0 := by
  induction j with
  | zero => simp [shell,indicator]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,shell]
    have hm : (2:ℝ)^j ≤ 2^(j+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
    by_cases h : ‖ξ‖ < 2^j
    · simp [indicator,h,h.trans_le hm,h.not_ge]
    by_cases h' : ‖ξ‖ < 2^(j+1)
    · simp [indicator,h,h',le_of_not_gt h]
    simp [indicator,h,h']

theorem block_sum {j : ℕ} (f : D) (hj : radius f < 2^j) :
    ∑ k ∈ Finset.range (j+1), block k f = f := by
  apply Subtype.ext
  apply Lp.ext
  rw [Submodule.coe_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun k => block_ae k f),support f] with ξ he hs
  simp only [he,shell_sum]
  split
  · rfl
  · rename_i h
    exact (hs (hj.trans_le (le_of_not_gt h))).symm

theorem block_above {j k : ℕ} (f : D) (hj : radius f < 2^j) (hk : j < k) :
    block k f = 0 := by
  apply Subtype.ext
  apply Lp.ext
  refine (block_ae k f).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  filter_upwards [support f] with ξ hs
  by_cases hx : ξ ∈ shell k
  · have hh : radius f < ‖ξ‖ := by
      cases k with
      | zero => omega
      | succ k =>
        exact hj.trans_le ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          (Nat.le_of_lt_succ hk)).trans hx.1)
    rw [indicator_of_mem hx,hs hh]
    rfl
  exact indicator_of_notMem hx _

theorem finite_blocks (f : D) :
    ∃ j : ℕ, (∑ k ∈ Finset.range (j+1), block k f = f) ∧ ∀ k > j, block k f = 0 := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (radius f) (by norm_num : (1:ℝ) < 2)
  exact ⟨j,block_sum f hj,fun _ hk => block_above f hj hk⟩

end Curvature.Initial.ScalarAssembly
