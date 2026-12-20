import Curvature.Angular.Comparison.Polynomial
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Scalar error estimate for the actual mask

The ceiling and the two scale inequalities of Lemma 80.65
(`st:p1-sphere:comparison`) hold for every positive scale. No bound of
one is imposed on the squared separation thresholds.
-/

open Finset

noncomputable section

namespace Curvature.Angular

def threshold (ρ c : ℝ) : ℝ := c ^ 2 * ρ ^ 2 / 4

def approxOrder (ρ c C : ℝ) : ℕ := ⌈4 / (c * C * ρ ^ 2)⌉₊

def errorPolynomial (N : ℕ) (a b u : ℝ) : ℝ :=
  u ^ N / a + N * u ^ (N - 1) + b * T N u

variable {ρ c C : ℝ}

theorem threshold_pos (hr : 0 < ρ) (hc : 0 < c) : 0 < threshold ρ c := by
  unfold threshold
  positivity

theorem approxOrder_pos (hr : 0 < ρ) (hc : 0 < c) (hC : 0 < C) :
    1 ≤ approxOrder ρ c C := Nat.one_le_ceil_iff.mpr (by positivity)

theorem approxOrder_bounds (hr : 0 < ρ) (hc : 0 < c) (hC : 0 < C) :
    let N := approxOrder ρ c C
    threshold ρ C * ((N : ℝ) - 1) ≤ C / c ∧
    1 / (threshold ρ c * ((N : ℝ) + 1)) ≤ C / c := by
  let t := 4 / (c * C * ρ ^ 2)
  have ht : 0 < t := by unfold t; positivity
  have ha := threshold_pos hr hc
  have hb := threshold_pos hr hC
  change threshold ρ C * ((⌈t⌉₊ : ℝ) - 1) ≤ C / c ∧
    1 / (threshold ρ c * ((⌈t⌉₊ : ℝ) + 1)) ≤ C / c
  constructor
  · have h : (⌈t⌉₊ : ℝ) - 1 ≤ t := (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one ht.le)).le
    apply (mul_le_mul_of_nonneg_left h hb.le).trans_eq
    unfold threshold t
    field_simp
  · have h : t ≤ (⌈t⌉₊ : ℝ) + 1 :=
      (Nat.le_ceil t).trans (le_add_of_nonneg_right zero_le_one)
    apply (div_le_div_of_nonneg_left zero_le_one (mul_pos ha ht)
      (mul_le_mul_of_nonneg_left h ha.le)).trans_eq
    unfold threshold t
    field_simp

theorem errorPolynomial_nonneg (N : ℕ) {a b u : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) : 0 ≤ errorPolynomial N a b u := by
  have ht := T_nonneg N hu
  unfold errorPolynomial
  positivity

/-- On each side only one of the two error terms needs a scale cut. -/
theorem mask_error (N : ℕ) {a b m u y : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hy : 0 < y) (he : y = 1 - u)
    (hnear : y < a → m = 0) (hfar : b < y → m = 1) :
    |m / y - y * T N u| ≤ errorPolynomial N a b u := by
  have ht := T_nonneg N hu
  have hp := errorPolynomial_nonneg N ha hb hu
  have hrem := T_remainder N hy he
  have hrem₀ : 0 ≤ y⁻¹ - y * T N u := by rw [hrem]; positivity
  rw [abs_le]
  constructor
  · rcases le_or_gt y b with h | h
    · have h₁ := mul_le_mul_of_nonneg_right h ht
      have h₂ : b * T N u ≤ errorPolynomial N a b u :=
        le_add_of_nonneg_left (by positivity)
      linarith only [h₁, h₂, div_nonneg hm.1 hy.le]
    · rw [hfar h, one_div]
      exact (neg_nonpos.mpr hp).trans hrem₀
  · rcases lt_or_ge y a with h | h
    · rw [hnear h, zero_div, zero_sub]
      exact (neg_nonpos.mpr (mul_nonneg hy.le ht)).trans hp
    · calc
        m / y - y * T N u ≤ 1 / y - y * T N u :=
          sub_le_sub (div_le_div_of_nonneg_right hm.2 hy.le) le_rfl
        _ = u ^ N / y + N * u ^ (N - 1) := by rw [one_div, hrem]
        _ ≤ errorPolynomial N a b u :=
          (add_le_add_left (div_le_div_of_nonneg_left (pow_nonneg hu _) ha h) _).trans
            (le_add_of_nonneg_right (mul_nonneg hb ht))

end Curvature.Angular
