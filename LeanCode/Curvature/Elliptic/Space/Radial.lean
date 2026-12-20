import Curvature.Elliptic.Conventions
import Curvature.Sobolev.Morrey.Oscillation

/-! # Exact near and far radial integrals in dimension three -/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Real Topology

namespace Curvature.Elliptic.Frequency

open Sobolev Morrey

variable {R : ℝ}

theorem sphere_three : (volume : Measure Point).toSphere univ = ENNReal.ofReal (4 * π) := by
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

theorem near_radius (hR : 0 < R) :
    (∫⁻ y : Point in ball 0 R, ENNReal.ofReal (‖y‖⁻¹) ^ (2 : ℝ)) = ENNReal.ofReal (4 * π * R) := by
  have he := radial_power_integral (0 : Point) hR one_pos (by norm_num [power])
  have hh : ENNReal.ofReal (3 * unitVolume 3) = ENNReal.ofReal (4 * π) := by
    simpa only [Nat.cast_ofNat] using (sphere_mass 3).symm.trans sphere_three
  have ha (x : Point) : ENNReal.ofReal (‖x‖⁻¹) ^ (2 : ℝ) = ENNReal.ofReal (radial 0 x) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), radial, sub_zero,
      show 1 - (↑(3 : ℕ) : ℝ) = -2 by norm_num, Real.rpow_neg (norm_nonneg _),
      Real.rpow_two, Real.rpow_two,inv_pow]
  simp_rw [ha]
  norm_num only [power, Nat.cast_ofNat, ENNReal.rpow_one, mul_one, sub_sub_cancel,
    div_one, Real.rpow_one] at he
  rw [he, ENNReal.ofReal_mul (by have := unitVolume_pos 3; positivity),hh,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * π)]

private theorem tail_integral (hR : 0 < R) :
    (∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (-2 : ℝ))) = ENNReal.ofReal R⁻¹ := by
  have hi : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℝ)) (Ioi R) :=
    (integrableOn_Ioi_rpow_iff hR).mpr (by norm_num)
  have he : 0 ≤ᵐ[volume.restrict (Ioi R)] (fun r ↦ r ^ (-2 : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ h ↦
      Real.rpow_nonneg (hR.le.trans (mem_Ioi.mp h).le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi he,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
  norm_num [Real.rpow_neg_one]

local notation "Sph" => Metric.sphere (0 : Point) 1
local notation "σ" => Measure.toSphere (volume : Measure Point)

theorem far_radius (hR : 0 < R) :
    (∫⁻ y : Point in (ball 0 R)ᶜ, ENNReal.ofReal ((‖y‖ ^ 2)⁻¹) ^ (2 : ℝ)) =
      ENNReal.ofReal (4 * π / R) := by
  let F := fun y : Point ↦ ENNReal.ofReal ((‖y‖ ^ 2)⁻¹) ^ (2 : ℝ)
  rw [← lintegral_indicator measurableSet_ball.compl]
  have hm : Measurable F := by unfold F; fun_prop
  rw [Extension.Ball.Density.polar_center 0 (hm.indicator measurableSet_ball.compl)]
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), (Ici R).indicator
        (fun s ↦ ENNReal.ofReal (s ^ (-2 : ℝ)) * σ univ) r := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr' := mem_Ioi.mp hr
      have hn (w : Sph) : ‖(0 : Point) + r • (w : Point)‖ = r := by
        rw [zero_add,norm_smul,norm_eq_of_mem_sphere w,Real.norm_of_nonneg hr'.le,mul_one]
      have hh (w : Sph) : (0 : Point) + r • (w : Point) ∈ (ball 0 R)ᶜ ↔ R ≤ r := by
        rw [mem_compl_iff, mem_ball, dist_zero_right, hn, not_lt]
      by_cases h : R ≤ r
      · have he (w : Sph) : (ball 0 R)ᶜ.indicator F (0 + r • (w : Point)) =
            ENNReal.ofReal (((r ^ 2)⁻¹) ^ (2 : ℕ)) := by
          rw [indicator_of_mem ((hh w).mpr h)]
          dsimp only [F]
          rw [hn, ENNReal.rpow_two, ENNReal.ofReal_pow (by positivity)]
        simp_rw [he]
        rw [indicator_of_mem (show r ∈ Ici R from h), lintegral_const, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg hr'.le, Real.rpow_two]
        congr 2
        norm_num
        field_simp
      · have hz (w : Sph) : (ball 0 R)ᶜ.indicator F (0 + r • (w : Point)) = 0 :=
          indicator_of_notMem (mt (hh w).mp h) _
        simp only [hz, lintegral_zero, mul_zero,
          indicator_of_notMem (show r ∉ Ici R from h)]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict_of_subset
        (Ici_subset_Ioi.mpr hR), ← restrict_Ioi_eq_restrict_Ici,
        lintegral_mul_const _ (by fun_prop), tail_integral hR, sphere_three,
        ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

end Curvature.Elliptic.Frequency
