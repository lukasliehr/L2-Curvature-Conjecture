import Curvature.Hilbert.Implicit.Domain

/-!
# Radii for the selection of a correction

Proposition 42.6 (`st:classical-extension:selection`). All parameters and
corrections in the two nested products use the sum norm. The closed ball
at zero translation sits strictly inside the open translated window.
-/

open Metric Set Curvature.Hilbert.ImplicitBall
noncomputable section

namespace Curvature.Extension.Selection

def radius (τ K : ℝ) (M : ℕ → ℝ) := min (τ / 4) (8 * K * M 2)⁻¹

def threshold (τ K : ℝ) (M : ℕ → ℝ) := radius τ K M / (8 * K * M 1)

structure Sizes (τ K : ℝ) (M : ℕ → ℝ) : Prop where
  tau_pos : 0 < τ
  K_ge : 1 ≤ K
  M_ge : ∀ i, 1 ≤ i → 1 ≤ M i

namespace Sizes

variable {τ K : ℝ} {M : ℕ → ℝ} (h : Sizes τ K M)
include h

theorem K_pos : 0 < K := zero_lt_one.trans_le h.K_ge

theorem M_pos (i : ℕ) (hi : 1 ≤ i) : 0 < M i := zero_lt_one.trans_le (h.M_ge _ hi)

theorem radius_pos : 0 < radius τ K M := by
  have := h.K_pos
  have := h.M_pos 2 (by decide)
  have := h.tau_pos
  unfold radius
  positivity

theorem radius_lt : 2 * radius τ K M < τ := by
  have h₀ : radius τ K M ≤ τ / 4 := min_le_left _ _
  linarith [h.tau_pos]

theorem contraction_size : M 2 * (2 * radius τ K M) ≤ 1 / (4 * K) := by
  have hM := h.M_pos 2 (by decide)
  have hK := h.K_pos
  have h₀ : radius τ K M ≤ (8 * K * M 2)⁻¹ := min_le_right _ _
  rw [← one_div, le_div_iff₀ (by positivity)] at h₀
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem threshold_pos : 0 < threshold τ K M := by
  have := h.K_pos
  have := h.M_pos 1 le_rfl
  have := h.radius_pos
  unfold threshold
  positivity

theorem threshold_le : 2 * threshold τ K M ≤ radius τ K M := by
  have ht := h.K_pos
  have hm := h.M_pos 1 le_rfl
  have hp := one_le_mul_of_one_le_of_one_le h.K_ge (h.M_ge 1 le_rfl)
  rw [threshold, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [h.radius_pos, mul_le_mul_of_nonneg_left hp h.radius_pos.le]

theorem scaled_seed {t : ℝ} (ht : t < 2 * threshold τ K M) :
    K * M 1 * t ≤ radius τ K M / 4 := by
  have hm := h.M_pos 1 le_rfl
  have hk := h.K_pos
  rw [threshold, ← mul_div_assoc, lt_div_iff₀ (by positivity)] at ht
  linarith

theorem shrink : K * (1 / (4 * K)) = 1 / 4 := by
  have := h.K_pos.ne'
  field_simp

variable {H P Z : Type*} [NormedAddCommGroup H] [NormedAddCommGroup P] [NormedAddCommGroup Z]

omit h in
theorem seed_small {u : Domain H P} (hu : u ∈ ball 0 (2 * threshold τ K M)) :
    ‖u.snd‖ < 2 * threshold τ K M := by
  rw [mem_ball, dist_zero_right, WithLp.prod_norm_eq_of_L1] at hu
  exact lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hu

theorem shifted {p : P} (hp : p ∈ closedBall 0 (threshold τ K M)) :
    pair (0 : H) p ∈ ball 0 (2 * threshold τ K M) := by
  rw [mem_closedBall, dist_zero_right] at hp
  rw [mem_ball, dist_zero_right, pair_norm, norm_zero]
  linarith [h.threshold_pos]

theorem in_range {p : P} {z : Z} (hp : ‖p‖ < 2 * threshold τ K M)
    (hz : z ∈ closedBall 0 (radius τ K M)) : ‖pair z p‖ ≤ 2 * radius τ K M := by
  rw [mem_closedBall, dist_zero_right] at hz
  rw [pair_norm]
  linarith [h.threshold_le]

theorem in_domain {p : P} {z : Z} (hp : ‖p‖ < 2 * threshold τ K M)
    (hz : z ∈ closedBall 0 (radius τ K M)) : pair z p ∈ ball 0 τ := by
  rw [mem_ball, dist_zero_right]
  exact (h.in_range hp hz).trans_lt h.radius_lt

end Sizes

end Curvature.Extension.Selection
