import Curvature.Registration.MatchedData.Basic
import Curvature.Registration.BallSup.Basic

/-!
# Smallness constants for terminal comparison

Definition 32.26 (`st:fd034-2:threshold`). The threshold uses only the
two radii, the metric comparison and the requested normal speed. Its
two entries independently control the boost and the normal velocity.
-/

open MeasureTheory Metric Set
open scoped Real

noncomputable section

namespace Curvature.Registration

open Harmonic (X)

namespace Threshold

def ballFactor (R : ℝ) : ℝ := (volume (ball (0 : X) R)).toReal ^ (1 / 4 : ℝ)
def K₄ (M : ℝ) : ℝ := M ^ (11 / 8 : ℝ)
def A₄ (R M : ℝ) : ℝ := 2 * ((1 + M) * ballFactor R + K₄ M + 1)
def L (R M : ℝ) : ℝ := 2 * (8 * M) ^ (7 / 8 : ℝ) * A₄ R M * BallSup.H R

def ε₀ (R₀ θ M C₁ : ℝ) : ℝ :=
  let l := L (R₀ + θ / 2) M
  min (1 / (8 * l)) (C₁ ^ 2 / (9 * M * l))

theorem K₄_pos {M : ℝ} (hM : 1 ≤ M) : 0 < K₄ M :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _

theorem ballFactor_pos {R : ℝ} (hR : 0 < R) : 0 < ballFactor R :=
  Real.rpow_pos_of_pos (BallSup.volume_pos hR) _

theorem A₄_pos {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M) : 0 < A₄ R M := by
  have := ballFactor_pos hR
  have := K₄_pos hM
  have := zero_lt_one.trans_le hM
  unfold A₄
  positivity

theorem L_pos {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M) : 0 < L R M := by
  have := A₄_pos hR hM
  have := BallSup.H_pos hR
  have := zero_lt_one.trans_le hM
  unfold L
  positivity

theorem positive {R₀ θ M C₁ : ℝ} (hr : 0 < R₀) (hθ : 0 < θ) (hm : 1 ≤ M)
    (hc : 0 < C₁) : 0 < ε₀ R₀ θ M C₁ := by
  have hl := L_pos (add_pos hr (half_pos hθ)) hm
  have := zero_lt_one.trans_le hm
  unfold ε₀
  dsimp only
  positivity

end Threshold

namespace CapParameters

variable (p : CapParameters)

abbrev K₄ : ℝ := Threshold.K₄ p.M
abbrev A₄ : ℝ := Threshold.A₄ p.R p.M
abbrev L : ℝ := Threshold.L p.R p.M
abbrev ε₀ : ℝ := Threshold.ε₀ p.R₀ p.θ p.M p.C₁

theorem G_ge : 1 ≤ p.G := by unfold G; linarith [p.one_le]
theorem G_pos : 0 < p.G := zero_lt_one.trans_le p.G_ge
theorem K₄_pos : 0 < p.K₄ := Threshold.K₄_pos p.one_le
theorem A₄_pos : 0 < p.A₄ := Threshold.A₄_pos p.R_pos p.one_le
theorem L_pos : 0 < p.L := Threshold.L_pos p.R_pos p.one_le
theorem ε₀_pos : 0 < p.ε₀ :=
  Threshold.positive p.radius_pos p.theta_pos p.one_le p.rate_pos

theorem small_bounds (h : p.κ + p.η ≤ p.ε₀) :
    p.L * (p.κ + p.η) ≤ 1 / 8 ∧
    9 * p.M * p.L * (p.κ + p.η) ≤ p.C₁ ^ 2 := by
  have hm := zero_lt_one.trans_le p.one_le
  have hl := p.L_pos
  change _ ≤ min (1 / (8 * p.L)) (p.C₁ ^ 2 / (9 * p.M * p.L)) at h
  obtain ⟨hu,hv⟩ := le_min_iff.mp h
  rw [le_div_iff₀ (by positivity)] at hu hv
  constructor <;> linarith

theorem improved_speed (h : p.κ + p.η ≤ p.ε₀) {ν n v : ℝ}
    (hν : 1 ≤ ν) (hν' : ν ≤ 1 + p.L * (p.κ + p.η)) (hn : n ≤ 1)
    (hv : v ≤ n * √p.M * √(ν^2 - 1)) :
    ν ≤ 9 / 8 ∧ v ≤ p.C₁ := by
  obtain ⟨hu,hw⟩ := p.small_bounds h
  have hm := zero_lt_one.trans_le p.one_le
  have hv₁ : ν ≤ 9 / 8 := by linarith
  have hv₂ : ν^2 - 1 ≤ 9 / 4 * (p.L * (p.κ + p.η)) := by
    have hh := mul_le_mul (show ν - 1 ≤ p.L * (p.κ + p.η) by linarith)
      (show ν + 1 ≤ 9 / 4 by linarith) (by linarith) (by linarith)
    linarith
  refine ⟨hv₁,hv.trans ((mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hn) (Real.sqrt_nonneg _)).trans ?_)⟩
  apply le_of_sq_le_sq _ p.rate_pos.le
  rw [mul_pow,Real.sq_sqrt hm.le,Real.sq_sqrt (by nlinarith : 0 ≤ ν^2 - 1)]
  linarith [mul_le_mul_of_nonneg_left hv₂ hm.le,sq_nonneg p.C₁]

end CapParameters
end Curvature.Registration
