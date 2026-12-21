import Curvature.Sequence.ChartSobolev.Transfer

/-!
# Numerical constants for the two chart bounds

For `st:fd189-1:chart-sobolev` extract all dependence on the physical
scale. The ratio of the two density factors contributes r⁻¹ in
the first estimate, and the inverse sixth root contributes r⁻¹ᐟ²
in the second.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sequence.CoverChart

def factor₂ : ℝ≥0∞ :=
  constant₂ * ENNReal.ofReal (upper^(1/6:ℝ) * lower^(-(1/2:ℝ)))

def factor₆ : ℝ≥0∞ := constant₆ * ENNReal.ofReal (lower^(-(1/6:ℝ)))

def bound : ℝ≥0∞ := max 1 (max (factor₂ * ENNReal.ofReal scale) (factor₆ * ENNReal.ofReal scale))
def S : ℝ := bound.toReal

theorem bound_finite : bound ≠ ⊤ := by
  have ha := constant₂_finite
  have hb := constant₆_finite
  unfold bound factor₂ factor₆
  finiteness

theorem ofReal_S : ENNReal.ofReal S = bound := ENNReal.ofReal_toReal bound_finite

theorem one_le_S : 1 ≤ S := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by exact ENNReal.toReal_nonneg : 0 ≤ S),
    ENNReal.ofReal_one,ofReal_S]
  exact le_max_left _ _

theorem one_le_scale : 1 ≤ scale := Real.one_le_sqrt.mpr (le_add_of_nonneg_right delta_pos.le)

variable {r : ℝ} (hr : 0 < r)
include hr

theorem up_six : up r 6 = ENNReal.ofReal (upper^(1/6:ℝ) * r^(1/2:ℝ)) := by
  rw [up,ENNReal.ofReal_rpow_of_pos (mul_pos upper_pos (pow_pos hr 3)),
    Real.mul_rpow upper_pos.le (pow_nonneg hr.le _),← Real.rpow_natCast_mul hr.le]
  norm_num

theorem down_pow (q : ℝ≥0∞) :
    down r q = ENNReal.ofReal (lower ^ (-(1/q.toReal)) * r ^ (3 * (-(1/q.toReal)))) := by
  have hp := mul_pos lower_pos (pow_pos hr 3)
  rw [down,ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hp),Real.inv_rpow hp.le,
    ← Real.rpow_neg hp.le,Real.mul_rpow lower_pos.le (pow_nonneg hr.le _),
    ← Real.rpow_natCast_mul hr.le,ENNReal.toReal_div,ENNReal.toReal_one,Nat.cast_ofNat]

theorem scale_two : up r 6 * constant₂ * down r 2 = factor₂ * ENNReal.ofReal r⁻¹ := by
  have hu := upper_pos
  have hl := lower_pos
  rw [up_six hr,down_pow hr,factor₂,mul_comm _ constant₂,mul_assoc,mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  have he : r^(1/2:ℝ) * r^(3 * (-(1/(2:ℝ)))) = r⁻¹ := by
    rw [← Real.rpow_add hr,show (1/2:ℝ) + 3 * (-(1/2:ℝ)) = -1 by norm_num,Real.rpow_neg_one]
  rw [ENNReal.toReal_ofNat,mul_mul_mul_comm,he]

theorem scale_six : constant₆ * down r 6 = factor₆ * ENNReal.ofReal (r^(-(1/2:ℝ))) := by
  rw [down_pow hr,ENNReal.toReal_ofNat,show (3:ℝ) * (-(1/6:ℝ)) = -(1/2:ℝ) by norm_num,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos lower_pos _).le,factor₆,mul_assoc]

theorem scaled_two (u v : ℝ≥0∞) :
    up r 6 * constant₂ * down r 2 * (u + ENNReal.ofReal (r*scale) * v) ≤
      ENNReal.ofReal S * (v + ENNReal.ofReal r⁻¹ * u) := by
  have hb : factor₂ * ENNReal.ofReal scale ≤ bound :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hc : factor₂ ≤ bound := le_trans
    (le_mul_of_one_le_right zero_le (by simpa using ENNReal.ofReal_le_ofReal one_le_scale)) hb
  have he : ENNReal.ofReal r⁻¹ * ENNReal.ofReal (r*scale) = ENNReal.ofReal scale := by
    rw [← ENNReal.ofReal_mul (by positivity),inv_mul_cancel_left₀ hr.ne']
  rw [scale_two hr,ofReal_S,mul_assoc,mul_add,← mul_assoc _ _ v,he,mul_add,
    add_comm v,mul_add bound,← mul_assoc factor₂ _ v]
  exact add_le_add (mul_le_mul_left hc _) (mul_le_mul_left hb _)

theorem scaled_six (u v : ℝ≥0∞) :
    constant₆ * down r 6 * (u + ENNReal.ofReal (r*scale) * v) ≤
      ENNReal.ofReal S * (ENNReal.ofReal (r^(-(1/2:ℝ))) * u + ENNReal.ofReal (r^(1/2:ℝ)) * v) := by
  have hb : factor₆ * ENNReal.ofReal scale ≤ bound :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hc : factor₆ ≤ bound := le_trans
    (le_mul_of_one_le_right zero_le (by simpa using ENNReal.ofReal_le_ofReal one_le_scale)) hb
  have he : ENNReal.ofReal (r^(-(1/2:ℝ))) * ENNReal.ofReal (r*scale) =
      ENNReal.ofReal scale * ENNReal.ofReal (r^(1/2:ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul scale_pos.le,
      ← mul_assoc,← Real.rpow_add_one hr.ne',show (-(1/2:ℝ))+1 = 1/2 by norm_num,mul_comm]
  rw [scale_six hr,ofReal_S,mul_assoc,mul_add,← mul_assoc _ _ v,he,mul_add,
    mul_assoc (ENNReal.ofReal scale),← mul_assoc factor₆ (ENNReal.ofReal scale),mul_add bound]
  exact add_le_add (mul_le_mul_left hc _) (mul_le_mul_left hb _)

end Curvature.Sequence.CoverChart
