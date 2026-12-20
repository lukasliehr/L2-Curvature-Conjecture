import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reflection moments of every order

Part 5, `sc:extension:moments`. The two generating series converge absolutely
on the entire real line. Their doubling identities give one common sequence
of extension coefficients for all derivative orders.
-/

open Filter
open scoped Topology

noncomputable section

namespace Curvature.Extension.Ball

def b (k : ℕ) : ℝ := -(2 : ℝ) ^ k

def c : ℕ → ℝ
  | 0 => 1
  | k + 1 => -2 * c k / (2 ^ (k + 1) - 1)

def u (k : ℕ) : ℝ := c k / (1 + 2 ^ k)

def S : ℝ := ∑' k, u k

def a (k : ℕ) : ℝ := u k / S

theorem b_eq (k : ℕ) : b k = -(2 : ℝ) ^ k := rfl
@[simp] theorem c_zero : c 0 = 1 := rfl
theorem c_succ (k : ℕ) : c (k + 1) = -2 * c k / (2 ^ (k + 1) - 1) := rfl

theorem denominator_pos (k : ℕ) : 0 < (2 : ℝ) ^ (k + 1) - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _))

theorem summable_c (t : ℝ) : Summable (fun k => c k * t ^ k) := by
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [ht.eventually (eventually_ge_atTop (4 * |t| + 1))] with k hk
  have hd := denominator_pos k
  have h : 4 * |t| ≤ (2 : ℝ) ^ (k + 1) - 1 :=
    le_sub_iff_add_le.mpr <| hk.trans <| pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
  simp only [c_succ, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hd, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
  rw [pow_succ |t|, div_mul_eq_mul_div, div_le_iff₀ hd]
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ |c k| * |t| ^ k by positivity)]

theorem summable_u_mul (t : ℝ) : Summable (fun k => u k * t ^ k) := by
  apply (summable_c t).abs.of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, u, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (1 : ℝ) + 2 ^ k),
    abs_mul]
  exact mul_le_mul_of_nonneg_right
    (div_le_self (abs_nonneg _) (by simp : (1 : ℝ) ≤ 1 + 2 ^ k)) (abs_nonneg _)

theorem summable_u : Summable u := by simpa using summable_u_mul 1

theorem c_even_nonneg (k : ℕ) : 0 ≤ c (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, c_succ, c_succ]
    apply div_nonneg _ (denominator_pos _).le
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ih)
        (denominator_pos _).le)

theorem even_pair_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ u (2 * k) + u (2 * k + 1) := by
  have hc := c_even_nonneg k
  have hd := denominator_pos (2 * k)
  have hpow : 2 ≤ (2 : ℝ) ^ (2 * k + 1) - 1 := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 ≤ 2 * k + 1)
    linarith
  have h : 2 * c (2 * k) / (2 ^ (2 * k + 1) - 1) ≤ c (2 * k) :=
    (div_le_iff₀ hd).mpr ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hpow hc))
  rw [u, u, c_succ, neg_mul, neg_div, neg_div, ← sub_eq_add_neg, sub_nonneg]
  exact div_le_div₀ hc h (by positivity) (by
    exact add_le_add_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) _)

theorem S_lower : 109 / 1890 ≤ S := by
  let v (k : ℕ) := u (k + 4)
  have hv : Summable v := (summable_nat_add_iff 4).mpr summable_u
  have he : Summable (fun k => v (2 * k)) := hv.comp_injective (by intro i j h; omega)
  have ho : Summable (fun k => v (2 * k + 1)) := hv.comp_injective (by intro i j h; change 2 * i + 1 = 2 * j + 1 at h; omega)
  have h : 0 ≤ ∑' k, v k := by
    rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
    apply tsum_nonneg
    intro k
    unfold v
    rw [show 2 * k + 4 = 2 * (k + 2) by omega, show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by omega]
    exact even_pair_nonneg (by omega)
  have h₄ : ∑ k ∈ Finset.range 4, u k = 109 / 1890 := by
    norm_num [Finset.sum_range_succ, u, c]
  rw [S, ← summable_u.sum_add_tsum_nat_add 4, h₄]
  exact le_add_of_nonneg_right h

theorem S_pos : 0 < S := lt_of_lt_of_le (by norm_num) S_lower

theorem summable_abs (m : ℕ) : Summable (fun k => |a k| * ((2 : ℝ) ^ k) ^ m) := by
  have hs := (summable_u_mul ((2 : ℝ) ^ m)).abs.mul_right S⁻¹
  apply hs.congr
  intro k
  rw [a, abs_div, abs_of_pos S_pos, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ m) ^ k),
    ← pow_mul, ← pow_mul, Nat.mul_comm m k, div_eq_mul_inv]
  ring

def F (t : ℝ) : ℝ := ∑' k, c k * t ^ k
def U (t : ℝ) : ℝ := ∑' k, u k * t ^ k

theorem F_double (t : ℝ) : F (2 * t) = (1 - 2 * t) * F t := by
  have hs := summable_c (2 * t)
  have ht := summable_c t
  have H : F (2 * t) - F t = (-2 * t) * F t := by
    unfold F
    rw [← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add, pow_zero, pow_zero, sub_self, zero_add,
      ← ht.tsum_mul_left]
    apply tsum_congr
    intro k
    rw [c_succ, mul_pow, pow_succ t]
    have hd := denominator_pos k
    field_simp
    ring
  linarith

theorem U_double (t : ℝ) : U (2 * t) + U t = F t := by
  unfold U F
  rw [← (summable_u_mul _).tsum_add (summable_u_mul _)]
  apply tsum_congr
  intro k
  rw [u, mul_pow]
  have h : (0 : ℝ) < 1 + 2 ^ k := by positivity
  field_simp
  ring

theorem F_pow_two (m : ℕ) : F ((2 : ℝ) ^ m) = 0 := by
  induction m with
  | zero =>
    have H := F_double (1 / 2)
    norm_num at H ⊢
    exact H
  | succ m ih => rw [pow_succ', F_double, ih, mul_zero]

theorem U_pow_two (m : ℕ) : U ((2 : ℝ) ^ m) = (-1) ^ m * S := by
  induction m with
  | zero => simp [U, S]
  | succ m ih =>
    have H := U_double ((2 : ℝ) ^ m)
    rw [F_pow_two, ih] at H
    rw [pow_succ', pow_succ (-1 : ℝ)]
    linarith

/-- All moments equal one, with a single coefficient sequence for every order. -/
theorem moment (m : ℕ) : HasSum (fun k => a k * b k ^ m) 1 := by
  have H := (summable_u_mul ((2 : ℝ) ^ m)).hasSum.mul_left (((-1 : ℝ) ^ m) / S)
  change HasSum _ (((-1 : ℝ) ^ m) / S * U ((2 : ℝ) ^ m)) at H
  have hs : (-1 : ℝ) ^ m / S * U ((2 : ℝ) ^ m) = 1 := by
    rw [U_pow_two, div_mul_eq_mul_div, ← mul_assoc, ← mul_pow]
    simp [S_pos.ne']
  rw [hs] at H
  apply H.congr_fun
  intro k
  rw [a, b_eq, ← neg_one_mul ((2 : ℝ) ^ k), mul_pow, ← pow_mul, ← pow_mul,
    Nat.mul_comm m k]
  ring

end Curvature.Extension.Ball
