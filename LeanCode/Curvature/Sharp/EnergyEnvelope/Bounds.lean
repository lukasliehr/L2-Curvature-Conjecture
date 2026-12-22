import Curvature.Sharp.EnergyEnvelope.Sums

/-!
# Uniform bounds for both envelope sequences

The trace estimate precedes its replacement by the full slab energy.
All constants are independent of the duration of the interval.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Sharp.Energy
open Sequence (ellTwo)

private theorem add_sq_le (a b : ℝ≥0∞) : a^2 + b^2 ≤ (a+b)^2 := by
  rw [add_sq]
  exact add_le_add le_self_add le_rfl

private theorem three (a b c : ℝ≥0∞) : (a+b+c)^2 ≤ 3 * (a^2+b^2+c^2) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift c to ℝ≥0 using hc
  have hr : ((a:ℝ)+b+c)^2 ≤ 3 * ((a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2) := by
    nlinarith only [sq_nonneg ((a:ℝ)-b),sq_nonneg ((a:ℝ)-c),sq_nonneg ((b:ℝ)-c)]
  have hn : (a+b+c)^2 ≤ 3 * (a^2+b^2+c^2) := by exact_mod_cast hr
  exact_mod_cast hn

variable {T : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (u : Energy T F) (C : Cutoff)
attribute [local instance] complete sepE sep

theorem dt_le_E : eLpNorm u.dt 2 (slab T) ≤ ENNReal.ofReal u.E := by
  rw [E_enorm]
  exact le_self_add.trans (le_self_add.trans le_self_add)

theorem initial_le_E : ‖u.initial‖ₑ ≤ ENNReal.ofReal u.E := by
  rw [E_enorm]
  exact le_add_self

theorem space_le_E : eLpNorm u.space 2 (time T) ≤ ENNReal.ofReal u.E := by
  rw [E_enorm]
  refine le_trans ?_ (le_self_add (a := eLpNorm u.dt 2 (slab T) + eLpNorm u.dx 2 (slab T) +
    eLpNorm u.v 2 (slab T)))
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,u.space_sq,add_comm]
  exact (add_le_add (pow_le_pow_left' le_add_self 2) le_rfl).trans (add_sq_le _ _)

theorem trace_energy :
    (∑' j, u.traceSize C j ^ 2) ≤ 42 * ENNReal.ofReal u.E ^ 2 := by
  refine (u.trace_sum C).trans ((add_le_add
    (mul_le_mul_right (pow_le_pow_left' u.initial_le_E 2) _)
    (mul_le_mul' (mul_le_mul_right u.dt_le_E _) u.space_le_E)).trans_eq ?_)
  ring

theorem trace_ellTwo :
    ellTwo (u.traceSize C) ≤ 35 * (‖u.initial‖ₑ +
      eLpNorm u.dt 2 (slab T) ^ (1/2:ℝ) * eLpNorm u.space 2 (time T) ^ (1/2:ℝ)) := by
  refine ellTwo_le ((u.trace_sum C).trans ?_)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul' (by norm_num : (28:ℝ≥0∞) ≤ 35^2) (add_sq_le _ _))
  have hs (x : ℝ≥0∞) : (x ^ (1/2:ℝ))^2 = x := by
    rw [one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]
  rw [mul_add,mul_pow,hs,hs,← mul_assoc]
  exact add_le_add (mul_le_mul_left (by norm_num : (14:ℝ≥0∞) ≤ 28) _) le_rfl

theorem N_sum :
    (∑' j, u.N C j ^ 2) ≤ 717 * ENNReal.ofReal u.E ^ 2 := by
  refine (ENNReal.tsum_le_tsum (fun j => three (u.dSize C j) (u.spatialSize C j)
    (u.traceSize C j))).trans ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_add]
  have h₁ := (u.dSize_sq C).trans (pow_le_pow_left' u.dt_le_E 2)
  have h₂ := (u.spatialSize_sq C).trans (mul_le_mul_right (pow_le_pow_left' u.space_le_E 2) _)
  refine (mul_le_mul_right (add_le_add (add_le_add h₁ h₂) (u.trace_energy C)) _).trans_eq ?_
  ring

theorem N_ellTwo : ellTwo (u.N C) ≤ 35 * ENNReal.ofReal u.E := by
  apply ellTwo_le
  rw [mul_pow]
  exact (u.N_sum C).trans (mul_le_mul_left (by norm_num : (717:ℝ≥0∞) ≤ 35^2) _)

theorem N_finite : ellTwo (u.N C) < ⊤ :=
  (u.N_ellTwo C).trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)

theorem trace_sum_finite : (∑' j, u.traceSize C j ^ 2) < ⊤ :=
  (u.trace_energy C).trans_lt (by finiteness)

end Curvature.Sharp.Energy
