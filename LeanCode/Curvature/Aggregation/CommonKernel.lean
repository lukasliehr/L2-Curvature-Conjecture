import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A common kernel for bulk and boundary errors

Definition `st:aggregation:master`. The kernel `𝓡_j(r) = r⁻³ + Λ^{-1/12}r⁻² + Λ^{-1/2}r⁻¹` with
`Λ = 2^j` and `r ≥ 1`. It is positive and decreasing in r.
-/

noncomputable section

namespace Curvature.Aggregation

/-- Definition `st:aggregation:master`, for an integer `j ≥ 0` and `r ≥ 1`. -/
def commonKernel (j : ℕ) (r : ℝ) : ℝ :=
  r^(-3:ℤ) + ((2:ℝ)^j)^(-1/12 : ℝ) * r^(-2:ℤ) + ((2:ℝ)^j)^(-1/2 : ℝ) * r^(-1:ℤ)

theorem commonKernel_pos (j : ℕ) {r : ℝ} (hr : 1 ≤ r) : 0 < commonKernel j r := by
  have h : 0 < r := one_pos.trans_le hr
  unfold commonKernel
  positivity

theorem commonKernel_anti (j : ℕ) {r r' : ℝ} (hr : 1 ≤ r) (h : r ≤ r') :
    commonKernel j r' ≤ commonKernel j r := by
  have h0 : 0 < r := one_pos.trans_le hr
  have h1 (n : ℕ) : r'^(-(n:ℤ)) ≤ r^(-(n:ℤ)) := by
    rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
    exact inv_anti₀ (pow_pos h0 n) (pow_le_pow_left₀ h0.le h n)
  exact add_le_add (add_le_add (h1 3) (mul_le_mul_of_nonneg_left (h1 2) (by positivity)))
    (mul_le_mul_of_nonneg_left (h1 1) (by positivity))

end Curvature.Aggregation
