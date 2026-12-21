import Curvature.Green.LogLapse.Basic

/-!
# Absorbing the three weighted products

For `st:global-maximal:lapse-W2`, apply the same elementary square
inequality to the cutoff error, the Ricci term and the second-form
product. Each uses one third of the fourth power set aside for
absorption. No division by a data-dependent size is needed.
-/

noncomputable section

namespace Curvature.Green.LogLapse

def cutoffCost (C : ℝ) : ℝ := 2*C + 6*C^2

private theorem product_le (a b : ℝ) : a*b ≤ a^2/216 + 54*b^2 := by
  linarith only [sq_nonneg (a - 108*b)]

private theorem cutoff_bound {C b db Δb : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 ≤ db) (hd' : db ≤ C) (hΔ : |Δb| ≤ C) :
    (1/2:ℝ) * (4*b^3*Δb + 12*b^2*db^2) ≤ b^2 * cutoffCost C := by
  have hh : b*Δb ≤ C := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hΔ) hb.1).trans
    (mul_le_of_le_one_left (hd.trans hd') hb.2)
  have he : db^2 ≤ C^2 := pow_le_pow_left₀ hd hd' _
  unfold cutoffCost
  linear_combination 2*b^2 * hh + 6*b^2 * he

theorem tested_lower {C b db Δb Δf H F Z A D Q : ℝ}
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ db) (hd' : db ≤ C) (hΔ : |Δb| ≤ C)
    (hz : 0 ≤ Z) (ha : 0 ≤ A) (hd₁ : 0 ≤ D) (hq : 0 ≤ Q) (hf : F = Z^2)
    (hl : (H^2 + F^2) / 36 ≤ 1/2 * Δf + Q * F + 2 * Z * A * D + 4 * (A^2)^2) :
    (b^2 * H)^2 + (b^2 * F)^2 ≤
      36 * (b^4 * Δf - F * (4*b^3*Δb + 12*b^2*db^2)) +
      72 * (54 * cutoffCost C ^ 2 + 54 * Q^2 + 58 * (A^2)^2 + D^2) := by
  have hf₀ : 0 ≤ F := hf.symm ▸ sq_nonneg Z
  have hc : F * (1/2 * (4*b^3*Δb + 12*b^2*db^2)) ≤
      (b^2 * F)^2/216 + 54 * cutoffCost C ^ 2 :=
    (mul_le_mul_of_nonneg_left (cutoff_bound hb hd hd' hΔ) hf₀).trans
      ((by ring : F * (b^2 * cutoffCost C) = b^2 * F * cutoffCost C).trans_le
        (product_le _ _))
  have hr : b^4 * (Q * F) ≤ (b^2 * F)^2/216 + 54*Q^2 := by
    refine le_trans ?_ (product_le (b^2*F) Q)
    rw [show b^4 * (Q * F) = b^2 * (b^2 * F * Q) by ring]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hb.1 hb.2)
  have hk : b^4 * (2 * Z * A * D) ≤ (b^2 * F)^2/216 + 54*(A^2)^2 + D^2 := by
    calc
      _ = b^3 * (2 * (b * Z * A) * D) := by ring
      _ ≤ 2 * (b * Z * A) * D := mul_le_of_le_one_left
        (by have := hb.1; positivity) (pow_le_one₀ hb.1 hb.2)
      _ ≤ b^2 * F * A^2 + D^2 := by rw [hf]; linarith only [sq_nonneg (b*Z*A-D)]
      _ ≤ _ := add_le_add (product_le _ _) le_rfl
  have hv := mul_le_of_le_one_left (show 0 ≤ 4 * (A^2)^2 by positivity)
    (pow_le_one₀ hb.1 hb.2 (n := 4))
  linear_combination 72*b^4 * hl + 72*hc + 72*hr + 72*hk + 72*hv + sq_nonneg (b^2 * H)

end Curvature.Green.LogLapse
