import Curvature.Sobolev.Morrey.Smooth

/-!
# Uniform oscillation from gradient bounds

In dimension three the radial kernel has integrable square outside the
unit ball and integrable power 6/5 inside. No global size condition on the
undifferentiated field is used.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Real Topology

namespace Curvature.Sobolev.Morrey

local notation "S" => Metric.sphere (0 : Domain 3) 1
local notation "σ" => Measure.toSphere (volume : Measure (Domain 3))

private theorem tail_integral :
    (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (-2 : ℝ))) = 1 := by
  have hi : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_iff one_pos).mpr (by norm_num)
  have he : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun r ↦ r ^ (-2 : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ h ↦
      Real.rpow_nonneg (zero_le_one.trans (mem_Ioi.mp h).le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi he,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos]
  norm_num

theorem radial_tail (x : Domain 3) :
    (∫⁻ y in (ball x 1)ᶜ, ENNReal.ofReal (radial x y) ^ (2 : ℝ)) =
      ENNReal.ofReal (3 * unitVolume 3) := by
  let F := fun y ↦ ENNReal.ofReal (radial x y) ^ (2 : ℝ)
  rw [← lintegral_indicator measurableSet_ball.compl]
  have hm : Measurable F := (radial_measurable x).ennreal_ofReal.pow_const _
  rw [Extension.Ball.Density.polar_center x (hm.indicator measurableSet_ball.compl)]
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), (Ici (1 : ℝ)).indicator
        (fun s ↦ ENNReal.ofReal (s ^ (-2 : ℝ)) * σ univ) r := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr' := mem_Ioi.mp hr
      have hh (w : S) : x + r • (w : Domain 3) ∈ (ball x 1)ᶜ ↔ 1 ≤ r := by
        rw [mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          norm_eq_of_mem_sphere w, Real.norm_of_nonneg hr'.le, mul_one, not_lt]
      by_cases h : 1 ≤ r
      · have he (w : S) : (ball x 1)ᶜ.indicator F (x + r • (w : Domain 3)) =
            ENNReal.ofReal ((r ^ (-2 : ℝ)) ^ (2 : ℝ)) := by
          rw [indicator_of_mem ((hh w).mpr h), show F = _ from rfl]
          dsimp only [F]
          rw [radial_scale _ _ hr', show 1 - (↑(3 : ℕ) : ℝ) = -2 by norm_num,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        simp_rw [he]
        rw [indicator_of_mem (show r ∈ Ici (1 : ℝ) from h), lintegral_const, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hr'.le, ← Real.rpow_add hr']
        norm_num
      · have hz (w : S) : (ball x 1)ᶜ.indicator F (x + r • (w : Domain 3)) = 0 :=
          indicator_of_notMem (mt (hh w).mp h) _
        simp only [hz, lintegral_zero, mul_zero,
          indicator_of_notMem (show r ∉ Ici (1 : ℝ) from h)]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict_of_subset
        (Ici_subset_Ioi.mpr one_pos), ← restrict_Ioi_eq_restrict_Ici,
        lintegral_mul_const _ (by fun_prop), tail_integral, one_mul, sphere_mass]
      norm_num

def oscillationFactor :=
  max ((3 * unitVolume 3 * constant 3 6)) ((3 * unitVolume 3) ^ (1 / 2 : ℝ))

theorem oscillationFactor_nonneg : 0 ≤ oscillationFactor :=
  le_trans (by have := unitVolume_pos 3; positivity : 0 ≤ (3 * unitVolume 3) ^ (1 / 2 : ℝ))
    (le_max_right _ _)

variable {E : Type*} [NormedAddCommGroup E]

theorem weighted_integral_three {g : Domain 3 → E} (hg : Continuous g) (x : Domain 3) (R : ℝ) :
    weightedIntegral g x R ≤
      ENNReal.ofReal oscillationFactor * (eLpNorm g 2 volume + eLpNorm g 6 volume) := by
  apply (setLIntegral_le_lintegral (ball x R) _).trans
  rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := 1)), add_comm, mul_add]
  apply add_le_add
  · have h := weighted_integral_holder (s := (ball x 1)ᶜ) Real.HolderConjugate.two_two
      hg.enorm.measurable x
    rw [radial_tail, ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg
      (by have := unitVolume_pos 3; positivity) (by positivity)] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  · have h := weighted_integral_holder (s := ball x 1)
      (Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 6)) hg.enorm.measurable x
    rw [radial_power_norm _ one_pos (by norm_num), Real.one_rpow, mul_one,
      ENNReal.ofReal_ofNat, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)

variable [NormedSpace ℝ E] {u : Domain 3 → E}

private theorem deviation_three (hu : ContDiff ℝ 1 u) (x : Domain 3) {R : ℝ} (hR : 0 < R) :
    deviation u x R ≤ volume (ball x R) *
      (ENNReal.ofReal (oscillationFactor / (3 * unitVolume 3)) *
        (eLpNorm (classicalGradient u) 2 volume + eLpNorm (classicalGradient u) 6 volume)) := by
  apply (deviation_bound hu x hR).trans
  apply (mul_le_mul_right (weighted_integral_three (classicalGradient_continuous hu) x R)
    _).trans_eq
  have hv := unitVolume_pos 3
  rw [← mul_assoc, ← mul_assoc, ball_volume _ hR,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), Nat.cast_ofNat]
  congr 2
  field_simp

def oscillationConstant := 9 * (oscillationFactor / (3 * unitVolume 3))

theorem oscillationConstant_nonneg : 0 ≤ oscillationConstant :=
  mul_nonneg (by norm_num) (div_nonneg oscillationFactor_nonneg
    (mul_nonneg (by norm_num) (unitVolume_pos _).le))

theorem smooth_oscillation (hu : ContDiff ℝ 1 u) (x y : Domain 3) :
    ‖u x - u y‖ₑ ≤ ENNReal.ofReal oscillationConstant *
        (eLpNorm (classicalGradient u) 2 volume + eLpNorm (classicalGradient u) 6 volume) := by
  by_cases he : x = y
  · simp [he]
  have hr := norm_sub_pos_iff.mpr he
  apply (pair_bound hu.continuous x y he (deviation_three hu x hr)
    (deviation_three hu y (by positivity))).trans_eq
  have hv := unitVolume_pos 3
  have ho := oscillationFactor_nonneg
  rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), oscillationConstant]
  congr 2
  ring

theorem oscillation (hu : ContDiff ℝ 1 u)
    (h₂ : MemLp (classicalGradient u) 2) (h₆ : MemLp (classicalGradient u) 6) :
    (⨆ x, ⨆ y, ‖u x - u y‖) ≤ oscillationConstant *
      ((eLpNorm (classicalGradient u) 2 volume).toReal +
       (eLpNorm (classicalGradient u) 6 volume).toReal) := by
  let C := oscillationConstant * ((eLpNorm (classicalGradient u) 2 volume).toReal +
       (eLpNorm (classicalGradient u) 6 volume).toReal)
  have he (x y) : ‖u x - u y‖ ≤ C := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨h₂.2.ne,h₆.2.ne⟩)) (smooth_oscillation hu x y)
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal oscillationConstant_nonneg,
      ENNReal.toReal_add h₂.2.ne h₆.2.ne] at hh
    exact hh
  exact ciSup_le fun x ↦ ciSup_le (he x)

end Curvature.Sobolev.Morrey
