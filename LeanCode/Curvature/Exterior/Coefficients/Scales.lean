import Curvature.Exterior.Buffered
import Curvature.Exterior.Interior.Basic

/-!
# Scales and buffers for the exterior coefficients

For `st:a16-exterior:coefficients`, the enlarged amplitude has one
inverse square-root factor in the radius, and its square has the
scale of the lapse defect. The inverse graph stays in the annulus on
which the lapse estimate is available.
-/

open Metric Set

namespace Curvature.Exterior.Coefficients

open Einstein (SpatialVector)
open Interior (O)

variable {p : Parameters} {η B : ℝ} {f : Fields}

section Size

variable (d : Input p η f)
include d

theorem delta_mem (j : ℕ) : η^2 / radius j ∈ Icc (0:ℝ) 1 := by
  have hr : 1 ≤ radius j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  exact ⟨div_nonneg (sq_nonneg _) (radius_pos j).le,
    (div_le_self (sq_nonneg η) hr).trans (pow_le_one₀ d.small.1 d.small.2)⟩

theorem enlarged_le (j : ℕ) :
    f.enlarged η j ≤ (p.K+1)*η*(radius j)^(-(1/2:ℝ)) := by
  have hr : 1 ≤ radius j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have he := (le_abs_self _).trans (envelope_entry_le (zero_le_one.trans p.size)
    d.small.1 d.square j)
  rw [Fields.enlarged,Fields.amplitude,add_mul,one_mul,add_mul,mul_comm _ (f.e j)]
  refine add_le_add (mul_le_mul_of_nonneg_right he
    (Real.rpow_nonneg (radius_pos j).le _)) ?_
  rw [div_eq_mul_inv,← Real.rpow_neg_one,sq]
  exact mul_le_mul (mul_le_of_le_one_left d.small.1 d.small.2)
    (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)) (by positivity) d.small.1

theorem enlarged_sq (j : ℕ) :
    f.enlarged η j ^ 2 ≤ (p.K+1)^2 * (η^2 / radius j) := by
  have hn : 0 ≤ f.enlarged η j := add_nonneg (d.amplitude_nonneg j) (delta_mem d j).1
  refine (pow_le_pow_left₀ hn (enlarged_le d j) 2).trans_eq ?_
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (radius_pos j).le,
    show -(1/2:ℝ) * ((2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one,div_eq_mul_inv,mul_assoc]

theorem decay (j : ℕ) (hB : 0 ≤ B) :
    B * f.enlarged η j / lengthScale (radius j) ≤
      (16*B*(p.K+1))*η*(radius j)^(-(3/2:ℝ)) := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (enlarged_le d j) hB)
    (scale_pos (radius_pos j)).le).trans_eq ?_
  rw [show -(3/2:ℝ) = -(1/2) + -1 by norm_num,Real.rpow_add (radius_pos j),
    Real.rpow_neg_one,lengthScale,div_eq_mul_inv]
  ring

end Size

variable {τ M H t : ℝ} {j : ℕ} {c z : SpatialVector} {C : ℕ → ℝ}
    {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}

theorem graph_buffer (h : Buffered d H Y) (hc : c ∈ buffer (radius j) 3)
    (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (1/4)) :
    c + lengthScale (radius j) • Y (t,z) ∈ buffer (radius j) 1 := by
  have hy : ‖Y (t,z)‖ < 9/32 := by
    have hs := h.inverse.close _ ht _ (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 3/8) hz)
    linarith only [norm_le_norm_sub_add (Y (t,z)) z,hs,mem_ball_zero_iff.mp hz]
  have hr := radius_pos j
  have he := abs_norm_sub_norm_le (c + lengthScale (radius j) • Y (t,z)) c
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (scale_pos hr).le] at he
  have hd := abs_lt.mp (he.trans_lt (mul_lt_mul_of_pos_left hy (scale_pos hr)))
  norm_num [buffer] at hc ⊢
  unfold lengthScale at hd ⊢
  constructor <;> linarith only [hd,hc,hr]

end Curvature.Exterior.Coefficients
