import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.IntervalCases

/-!
# Polynomial weights

Lemmas `st:aggregation:weights` and `st:fd140-1:powers`. The sequence `q^r/2^q`
converges to zero, so its supremum is finite. Writing `(κ/2)^(p-r)` through
`2^(-p)` gives the weighted bound, and it is applied to the derivatives of
`(s-1)^p` of order zero, one and two.
-/

open Filter Polynomial Set
open scoped Topology
noncomputable section

namespace Curvature.AngularCutoff.Weights

/-- The supremum of `q^r 2^(-q)` over all natural `q`, with `0^0 = 1`. -/
def supremum (r : ℕ) : ℝ := ⨆ q : ℕ, (q : ℝ) ^ r * (1 / 2) ^ q

/-- The constant `K_r`. -/
def weight (κ : ℝ) (r : ℕ) : ℝ := (2 / κ) ^ r * supremum r

/-- The supremum defining `K_r` is finite. -/
theorem supremum_finite (r : ℕ) :
    BddAbove (range fun q : ℕ => (q : ℝ) ^ r * (1 / 2) ^ q) ∧
      ∀ q : ℕ, (q : ℝ) ^ r * (1 / 2) ^ q ≤ supremum r := by
  have h : BddAbove (range fun q : ℕ => (q : ℝ) ^ r * (1 / 2) ^ q) :=
    (tendsto_pow_const_mul_const_pow_of_lt_one r (by norm_num) (by norm_num)).bddAbove_range
  exact ⟨h, le_ciSup h⟩

theorem supremum_nonneg (r : ℕ) : 0 ≤ supremum r :=
  (by positivity : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ r * (1 / 2) ^ 0).trans ((supremum_finite r).2 0)

theorem weight_nonneg {κ : ℝ} (hκ : 0 < κ) (r : ℕ) : 0 ≤ weight κ r :=
  mul_nonneg (by positivity) (supremum_nonneg r)

/-- The weighted power bound, including `β = 0` and `p = r`. -/
theorem bound {κ β : ℝ} (hκ : 0 < κ) (hβ : |β| ≤ κ / 2) {p r : ℕ} (hp : r ≤ p) :
    (p : ℝ) ^ r * |β| ^ (p - r) ≤ weight κ r * κ ^ p := by
  calc
    _ ≤ (p : ℝ) ^ r * (κ / 2) ^ (p - r) := by gcongr
    _ = (2 / κ) ^ r * ((p : ℝ) ^ r * (1 / 2) ^ p) * κ ^ p := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp
      rw [Nat.add_sub_cancel_left, div_pow, div_pow, div_pow, one_pow, pow_add 2, pow_add κ]
      field_simp
    _ ≤ _ := by
      rw [weight]
      gcongr
      exact (supremum_finite r).2 p

/-- The polynomials `A_p` and `V_p = A_p + s A_p'`. -/
def lapse (p : ℕ) : ℝ[X] := (X - 1) ^ p
def volume (p : ℕ) : ℝ[X] := lapse p + X * derivative (lapse p)

theorem lapse_eval (p : ℕ) (s : ℝ) : (lapse p).eval s = (s - 1) ^ p ∧
    (derivative (lapse p)).eval s = p * (s - 1) ^ (p - 1) ∧
    (derivative (derivative (lapse p))).eval s = p * (p - 1 : ℕ) * (s - 1) ^ (p - 2) := by
  have hd : derivative (X - 1 : ℝ[X]) = 1 := by simp
  refine ⟨by simp [lapse], by simp [lapse, derivative_pow, hd], ?_⟩
  simp [lapse, derivative_pow, hd, mul_assoc, Nat.sub_sub]

/-- The polynomial derivatives are derivatives of the associated functions. -/
theorem lapse_deriv (p : ℕ) (s : ℝ) :
    HasDerivAt (fun x => (lapse p).eval x) ((derivative (lapse p)).eval s) s ∧
    HasDerivAt (fun x => (volume p).eval x) ((derivative (volume p)).eval s) s ∧
    (volume p).eval s = (lapse p).eval s + s * (derivative (lapse p)).eval s :=
  ⟨(lapse p).hasDerivAt s, (volume p).hasDerivAt s, by simp [volume]⟩

private theorem order {s : ℝ} (hs : |s - 1| ≤ (1 / 64 : ℝ) / 2) (p j : ℕ) {c : ℝ}
    (hc : |c| ≤ (p : ℝ) ^ j) (h₀ : p < j → c = 0) :
    |c * (s - 1) ^ (p - j)| ≤ weight (1 / 64) j * (1 / 64) ^ p := by
  rcases lt_or_ge p j with h | h
  · rw [h₀ h, zero_mul, abs_zero]
    exact mul_nonneg (weight_nonneg (by norm_num) j) (by positivity)
  · rw [abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (bound (by norm_num) hs h)

/-- One absolute constant bounds both polynomials and their first derivatives. -/
theorem powers : ∃ C > (0 : ℝ), ∀ (p : ℕ) (s : ℝ), |s - 1| ≤ (1 / 64 : ℝ) / 2 →
    |(lapse p).eval s| + |(derivative (lapse p)).eval s| + |(volume p).eval s| +
      |(derivative (volume p)).eval s| ≤ C * (1 / 64) ^ p := by
  let K := weight (1 / 64)
  have hK (j) : 0 ≤ K j := weight_nonneg (by norm_num) j
  refine ⟨2 * K 0 + 7 * K 1 + 2 * K 2 + 1, by linarith [hK 0, hK 1, hK 2], fun p s hs => ?_⟩
  obtain ⟨e₀, e₁, e₂⟩ := lapse_eval p s
  have b₀ := order hs p 0 (c := 1) (by simp) (by simp)
  have b₁ := order hs p 1 (c := p) (by simp) (fun h => by simp [Nat.lt_one_iff.mp h])
  have b₂ := order hs p 2 (c := p * (p - 1 : ℕ)) (by
      rw [abs_of_nonneg (by positivity), sq]
      gcongr
      exact Nat.sub_le p 1) (fun h => by interval_cases p <;> simp)
  rw [one_mul, Nat.sub_zero, ← e₀] at b₀
  rw [← e₁] at b₁
  rw [← e₂] at b₂
  have hs₂ : |s| ≤ 2 := by
    rw [abs_le] at hs ⊢
    constructor <;> linarith
  have hx (x : ℝ) : |s * x| ≤ 2 * |x| := by
    rw [abs_mul]
    gcongr
  have ev : (volume p).eval s = (lapse p).eval s + s * (derivative (lapse p)).eval s :=
    (lapse_deriv p s).2.2
  have ev' : (derivative (volume p)).eval s = 2 * (derivative (lapse p)).eval s +
      s * (derivative (derivative (lapse p))).eval s := by
    simp [volume]
    ring
  have hκ : (0 : ℝ) ≤ (1 / 64) ^ p := by positivity
  have v₁ := (abs_add_le ((lapse p).eval s) (s * (derivative (lapse p)).eval s)).trans
    (add_le_add_right (hx _) _)
  have v₂ := (abs_add_le (2 * (derivative (lapse p)).eval s)
    (s * (derivative (derivative (lapse p))).eval s)).trans
      (add_le_add_right (hx _) _)
  rw [← ev] at v₁
  rw [← ev', abs_mul, abs_two] at v₂
  change |(lapse p).eval s| ≤ K 0 * _ at b₀
  change |(derivative (lapse p)).eval s| ≤ K 1 * _ at b₁
  change |(derivative (derivative (lapse p))).eval s| ≤ K 2 * _ at b₂
  nlinarith [mul_nonneg (hK 1) hκ]

end Curvature.AngularCutoff.Weights
