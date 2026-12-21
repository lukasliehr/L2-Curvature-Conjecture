import Curvature.Wave.Multipliers.Constants

/-!
# Constants for the support-independent energy estimate

For `st:a3-linear-wave:support-independent`, the multiplier constants
in the bound on the time derivative use order `s-1`. The finite square
sum of the commutators uses order `s`. These constants are independent
of both the spatial supports and the optional projection.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Wave.SupportBound

def K (d : ℕ) (M : ℝ) : ℝ := ((d : ℝ) + 3) / 2 * M

def D (d s : ℕ) (lam M : ℝ) : ℝ :=
  Multipliers.P d (s-1) * Multipliers.Q lam M (s-1) *
    (1 + ((d : ℝ)+1) * Multipliers.P d (s-1) * M * Multipliers.D d (s-1))

def a (d s : ℕ) (lam M : ℝ) : ℝ :=
  1 + Multipliers.L d s * M * D d s lam M

def b (d s : ℕ) (lam M : ℝ) : ℝ :=
  Multipliers.L d s * M * (D d s lam M + d + 1)

def rate (d s : ℕ) (lam M : ℝ) : ℝ :=
  (K d M + Multipliers.D d s * b d s lam M) / lam

def energyConstant (d s : ℕ) (T lam Λ M : ℝ) : ℝ :=
  Multipliers.D d s * Real.exp ((K d M + Multipliers.D d s * b d s lam M) * T / lam) *
    max (Real.sqrt (Λ / lam)) (a d s lam M / lam)

variable {d s : ℕ} {T lam Λ M : ℝ}

theorem K_nonneg (d : ℕ) (hM : 0 ≤ M) : 0 ≤ K d M := by
  unfold K
  positivity

theorem D_nonneg (d s : ℕ) (hl : 0 < lam) (hM : 0 ≤ M) : 0 ≤ D d s lam M := by
  have hp := Multipliers.P_nonneg d (s-1)
  have hq := Multipliers.Q_pos hl M (s-1)
  have hd := zero_lt_one.trans_le (Multipliers.one_le_D d (s-1))
  unfold D
  positivity

theorem a_pos (d s : ℕ) (hl : 0 < lam) (hM : 0 ≤ M) : 0 < a d s lam M := by
  have hd := D_nonneg d s hl hM
  unfold a Multipliers.L
  positivity

theorem b_nonneg (d s : ℕ) (hl : 0 < lam) (hM : 0 ≤ M) : 0 ≤ b d s lam M := by
  have hd := D_nonneg d s hl hM
  unfold b Multipliers.L
  positivity

theorem rate_nonneg (d s : ℕ) (hl : 0 < lam) (hM : 0 ≤ M) : 0 ≤ rate d s lam M :=
  div_nonneg (add_nonneg (K_nonneg d hM)
    (mul_nonneg (zero_le_one.trans (Multipliers.one_le_D d s)) (b_nonneg d s hl hM))) hl.le

theorem energyConstant_pos (d s : ℕ) (T Λ : ℝ) (hl : 0 < lam) (hM : 0 ≤ M) :
    0 < energyConstant d s T lam Λ M :=
  mul_pos (mul_pos (zero_lt_one.trans_le (Multipliers.one_le_D d s)) (Real.exp_pos _))
    (lt_max_of_lt_right (div_pos (a_pos d s hl hM) hl))

theorem energyConstant_eq (d s : ℕ) (T lam Λ M : ℝ) :
    energyConstant d s T lam Λ M = Multipliers.D d s * Real.exp (rate d s lam M * T) *
      max (Real.sqrt (Λ / lam)) (a d s lam M / lam) := by
  rw [energyConstant,rate,div_mul_eq_mul_div]

/-- Collect the two coefficients in the lower-order estimate for U'. -/
theorem derivative_bound {V F U : ℝ} (hl : 0 < lam) (hM : 0 ≤ M)
    (hU : 0 ≤ U) (hF : 0 ≤ F)
    (hv : V ≤ Multipliers.P d (s-1) * Multipliers.Q lam M (s-1) *
      (F + ((d:ℝ)+1) * Multipliers.P d (s-1) * M * Multipliers.D d (s-1) * U)) :
    V ≤ D d s lam M * (F + U) := by
  let c := ((d:ℝ)+1) * Multipliers.P d (s-1) * M * Multipliers.D d (s-1)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Multipliers.P_nonneg _ _)) hM) (zero_le_one.trans (Multipliers.one_le_D _ _))
  apply hv.trans
  conv_rhs => rw [D,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Multipliers.P_nonneg _ _)
    (Multipliers.Q_pos hl _ _).le)
  change F + c * U ≤ (1+c) * (F+U)
  linarith only [hU,mul_nonneg hc hF]

end Curvature.Wave.SupportBound
