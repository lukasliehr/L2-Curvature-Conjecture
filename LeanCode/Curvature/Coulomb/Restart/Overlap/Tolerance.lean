import Curvature.Coulomb.Restart.Constants

/-!
# The tolerance for the overlap with an old Coulomb frame

The number `η₀(C_S,K,C_*) = min{1/2, γ₀(C_S,K)/(1 + C_*)}` of Corollary
`st:coulomb-restart:smooth-family:overlap` and the sizes that enter its proof.
-/

noncomputable section

namespace Curvature.Coulomb.Overlap

/-- `η₀(C_S,K,C_*) = min{1/2, γ₀/(1 + C_*)}` with `γ₀ = γ₀(C_S,K)`. -/
def tolerance (C_S K Cst : ℝ) : ℝ := min (1 / 2) (windowThreshold C_S K / (1 + Cst))

variable {C_S K Cst : ℝ}

theorem tolerance_pos (hC : 1 ≤ C_S) (h : 0 < Cst) : 0 < tolerance C_S K Cst :=
  lt_min (by norm_num) (div_pos (windowThreshold_pos hC) (by linarith))

theorem tolerance_le_half : tolerance C_S K Cst ≤ 1 / 2 := min_le_left _ _

theorem tolerance_le (hC : 1 ≤ C_S) (h : 0 < Cst) :
    tolerance C_S K Cst ≤ windowThreshold C_S K :=
  (min_le_right _ _).trans (div_le_self (windowThreshold_pos hC).le (by linarith))

/-- The coefficient in the absorption, `C_S·C_S^{1/2}(γ₀ + 2C_Rγ₀ + η) < 1` for `η ≤ γ₀`. -/
theorem absorption (hC : 1 ≤ C_S) {η p q : ℝ} (hη : η ≤ windowThreshold C_S K)
    (hp : p ≤ C_S ^ (1 / 2 : ℝ) *
      (windowThreshold C_S K + 2 * inverseConstant C_S K * windowThreshold C_S K))
    (hq : q ≤ C_S ^ (1 / 2 : ℝ) * η) : C_S * (p + q) < 1 := by
  have h₀ : 0 < C_S := zero_lt_one.trans_le hC
  have hγ := windowThreshold_pos (K := K) hC
  have hR := inverseConstant_one_le (K := K) hC
  have hr := window_radius (K := K) hC
  have h₁ := sup_radius (K := K) hC
  have hs : 0 < C_S ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h₀ _
  have he : C_S * C_S ^ (1 / 2 : ℝ) = C_S ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one C_S, ← Real.rpow_mul h₀.le, ← Real.rpow_add h₀]
    norm_num
  have h₂ : p + q ≤ C_S ^ (1 / 2 : ℝ) * gaugeRadius C_S K := by
    have h₃ : windowThreshold C_S K + 2 * inverseConstant C_S K * windowThreshold C_S K + η ≤
        gaugeRadius C_S K := by nlinarith
    refine (add_le_add hp hq).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h₃ hs.le
  have h₄ : C_S * (p + q) ≤ C_S ^ (3 / 2 : ℝ) * gaugeRadius C_S K := by
    rw [← he, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ h₀.le
  rw [supConstant, mul_assoc] at h₁
  linarith

end Curvature.Coulomb.Overlap
