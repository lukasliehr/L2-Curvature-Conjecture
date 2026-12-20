import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring

/-!
# Scalar polynomials for the angular comparison

Lemmas 80.64 and 80.65 (`st:p1-sphere:positive`, `st:p1-sphere:comparison`).
Indexing the derivative sum from zero makes its coefficient the positive
integer `j + 1`. Its range is empty for `N = 1`.
-/

open Finset

noncomputable section

namespace Curvature.Angular

def P (N : ℕ) (u : ℝ) : ℝ := ∑ j ∈ range N, u ^ j

def T (N : ℕ) (u : ℝ) : ℝ := ∑ j ∈ range (N - 1), ((j : ℝ) + 1) * u ^ j

theorem T_nonneg (N : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ T N u := by
  unfold T
  positivity

theorem P_telescope (N : ℕ) (u : ℝ) : (1 - u) * P N u = 1 - u ^ N := by
  unfold P
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

theorem T_telescope (N : ℕ) (u : ℝ) :
    (1 - u) * T N u = P N u - N * u ^ (N - 1) := by
  cases N with
  | zero => simp [T, P]
  | succ N =>
    simp only [T, P, Nat.succ_sub_one]
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add, ih, sum_range_succ (n := N + 1), pow_succ]
      push_cast
      ring

theorem T_remainder (N : ℕ) {u y : ℝ} (hy : 0 < y) (he : y = 1 - u) :
    y⁻¹ - y * T N u = u ^ N / y + N * u ^ (N - 1) := by
  have ht := T_telescope N u
  have hp := P_telescope N u
  rw [← he] at ht hp
  rw [ht]
  field_simp
  linarith

end Curvature.Angular
