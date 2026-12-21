import Curvature.Parabolic.Coefficients.Time

/-!
# Quantitative restrictions imposed by the graph time

The zero-coefficient cases use the same estimates as nonzero
coefficients. The threshold and the time each give one eighth
toward the contraction bound.
-/

open scoped Real
noncomputable section

namespace Curvature.Parabolic.Coefficients

variable {Cc K r G η T : ℝ}

theorem R_pos (hK : 0 ≤ K) : 0 < R K := add_pos_of_nonneg_of_pos hK one_pos

theorem ρ_pos (hK : 0 ≤ K) : 0 < ρ K := mul_pos CS_pos (R_pos hK)

theorem Λ_nonneg (hC : 1 ≤ Cc) (K : ℝ) (hr : 0 < r) (hG : 0 ≤ G) :
    0 ≤ Λ Cc K r G := by
  have hc := one_pos.trans_le hC
  unfold Λ
  positivity

theorem CH_lower : 12 ≤ CH := by
  unfold CH
  linarith only [Real.add_one_le_exp (1:ℝ)]

theorem δ₀_small : CH * CA * δ₀ ≤ 1/8 := by linarith only [δ₀_bound]

private theorem inverse_bound (hT : 0 ≤ T) {x : ℝ} (h : x ≠ 0 → T ≤ 1/x^2) :
    x * √T ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt hT,one_pow]
  exact (le_div_iff₀' (sq_pos_of_ne_zero hx)).mp (h hx)

theorem Tstar_le_one (Cc K r η G : ℝ) : Tstar Cc K r η G ≤ 1 :=
  (le_Tstar.mp le_rfl).1

theorem slope_small (hη : 0 < η) (h : T ≤ Tstar Cc K r η G) : CE * √T ≤ η :=
  (le_div_iff₀' CE_pos).mp ((Real.sqrt_le_iff).mpr
    ⟨(div_pos hη CE_pos).le,(le_Tstar.mp h).2.2.1⟩)

theorem C₂_small (hT : 0 ≤ T) (h : T ≤ Tstar Cc K r η G) :
    CH * C₂ Cc K r G * √T ≤ 1/8 := by
  linarith only [inverse_bound hT (le_Tstar.mp h).2.2.2.1]

theorem M_small (hT : 0 ≤ T) (h : T ≤ Tstar Cc K r η G) :
    M Cc K r G * √T ≤ 1/4 := by
  linarith only [inverse_bound hT (le_Tstar.mp h).2.2.2.2]

theorem C₂_bound (hC : 1 ≤ Cc) (hK : 0 ≤ K) (hr : 0 < r) (hG : 0 ≤ G) :
    CA * Λ Cc K r G + CA * R K * (CS * G + Λ Cc K r G) + Λ Cc K r G ≤ C₂ Cc K r G := by
  have hL := Λ_nonneg hC K hr hG
  have hc := CA_pos
  have hR := R_pos hK
  unfold C₂
  linarith only [show 0 ≤ (CA+1+CA*R K) * Λ Cc K r G by positivity]

theorem contraction_small (hT : 0 ≤ T) (h : T ≤ Tstar Cc K r η G) :
    CH * (CA * δ₀ + C₂ Cc K r G * √T) ≤ 1/4 := by
  linarith only [δ₀_small,C₂_small hT h]

theorem zero_small (hC : 1 ≤ Cc) (hr : 0 < r) (hG : 0 ≤ G)
    (hT : 0 ≤ T) (h : T ≤ Tstar Cc K r η G) :
    CH * (K + 2 * CP * Λ Cc K r G * K + Λ Cc K r G) * √T ≤ 1/4 := by
  have hh := M_small hT h
  unfold M at hh
  linarith only [hh,mul_nonneg (mul_nonneg CH_pos.le (Λ_nonneg hC K hr hG)) (Real.sqrt_nonneg T)]

end Curvature.Parabolic.Coefficients
