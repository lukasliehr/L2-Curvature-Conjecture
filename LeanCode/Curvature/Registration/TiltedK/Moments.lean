import Curvature.Registration.TiltedK.Column
import Curvature.Parabolic.Background.Bochner
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Fourth moments from separate slice bounds

For `st:fd034-2:tilted-k`, Cauchy–Schwarz pairs the cube of the
second form with either the form itself or its derivative. Both
estimates retain the same density factor. The three scalar bounds
enter jointly, so no extra factor is needed in the fourth root.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real

noncomputable section

namespace Curvature.Registration.TiltedK

open Harmonic (X)

theorem fourth_power {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℝ}
    (hf : MemLp f 4 μ) : lpNorm f 4 μ ^ 4 = ∫ x, f x ^ 4 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.1,
    ← Real.rpow_mul_natCast (integral_nonneg (fun _ => by positivity))]
  norm_num
  apply integral_congr_ae
  filter_upwards with x
  change |f x| ^ 4 = f x ^ 4
  rw [← abs_pow,abs_of_nonneg (show 0 ≤ f x ^ 4 by positivity)]

theorem fourth_integrable {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℝ}
    (hf : MemLp f 4 μ) : Integrable (fun x => f x ^ 4) μ := by
  have he : (fun x => ‖f x‖ ^ (4:ℝ≥0∞).toReal) = fun x => f x ^ 4 := by
    funext x
    rw [Real.norm_eq_abs,show (4:ℝ≥0∞).toReal = ↑(4:ℕ) by norm_num,Real.rpow_natCast,
      ← abs_pow,abs_of_nonneg (by positivity)]
  rw [← he]
  exact hf.integrable_norm_rpow (by norm_num) (by norm_num)

theorem slice_product {r R D a b : ℝ} (hr : r ≤ R)
    {f g : X → ℝ} (hf : ContinuousOn f (closedBall 0 R)) (hg : ContinuousOn g (closedBall 0 R))
    (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (∫ x in ball (0:X) r, f x ^ 6) ≤ D * a ^ 6)
    (hv : (∫ x in ball (0:X) r, g x ^ 2) ≤ D * b ^ 2) :
    (∫ x in ball (0:X) r, f x ^ 3 * g x) ≤ D * a ^ 3 * b := by
  let μ := volume.restrict (ball (0:X) r)
  have hsub : ball (0:X) r ⊆ closedBall 0 R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hr)
  have hl (u : X → ℝ) (hc : ContinuousOn u (closedBall 0 R)) : MemLp u 2 μ :=
    (memLp_two_iff_integrable_sq ((hc.mono hsub).aestronglyMeasurable measurableSet_ball)).mpr
      (((hc.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub)
  have hf' := hl (fun x => f x ^ 3) (hf.pow 3)
  have hg' := hl g hg
  obtain ⟨hi,hh⟩ := Parabolic.integral_cauchy_schwarz hf' hg'
  have hu' : (∫ x, ‖f x ^ 3‖ ^ 2 ∂μ) ≤ D * (a^3)^2 := by
    simpa only [Real.norm_eq_abs,sq_abs,← pow_mul,show 3 * 2 = 6 by rfl] using hu
  have hv' : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ D * b^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using hv
  refine (integral_mono (hf'.integrable_mul hg') hi (fun x => ?_)).trans
    (hh.trans ((mul_le_mul (Real.sqrt_le_sqrt hu') (Real.sqrt_le_sqrt hv')
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_))
  · change f x ^ 3 * g x ≤ ‖f x ^ 3‖ * ‖g x‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,← abs_mul]
    exact le_abs_self _
  · rw [Real.sqrt_mul hD,Real.sqrt_mul hD,Real.sqrt_sq (pow_nonneg ha _),Real.sqrt_sq hb]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt hD,mul_assoc]

theorem numerical {M η a b d : ℝ} (hM : 1 ≤ M) (hη : 0 ≤ η)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : a + b + d ≤ M * η) :
    M ^ (3 / 2 : ℝ) * b ^ 3 * (a + 2*d) ≤ (Threshold.K₄ M * η) ^ 4 := by
  have hm := zero_lt_one.trans_le hM
  have hb' : b ≤ M * η := by linarith
  have hx : b * (a + 2*d) ≤ (M * η) ^ 2 := by
    have hu := (sq_le_sq₀ (by positivity) (mul_nonneg hm.le hη)).mpr hs
    nlinarith [mul_nonneg ha hb,mul_nonneg ha hd,sq_nonneg a,sq_nonneg b,sq_nonneg d]
  calc
    _ = M ^ (3 / 2 : ℝ) * (b ^ 2 * (b * (a + 2*d))) := by ring
    _ ≤ M ^ (3 / 2 : ℝ) * ((M * η) ^ 2 * (M * η) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ((sq_le_sq₀ hb (by positivity)).mpr hb') hx
        (by positivity) (by positivity)) (by positivity)
    _ = (Threshold.K₄ M * η) ^ 4 := by
      rw [← pow_add,show 2 + 2 = 4 from rfl,mul_pow,Threshold.K₄,mul_pow,← mul_assoc,
        ← Real.rpow_mul_natCast hm.le,← Real.rpow_natCast M 4,← Real.rpow_add hm]
      norm_num

end Curvature.Registration.TiltedK
