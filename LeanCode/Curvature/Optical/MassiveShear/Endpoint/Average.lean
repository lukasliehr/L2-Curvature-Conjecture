import Curvature.Optical.Massive.Slice.Morrey.Bound

/-!
# Morrey's estimate averaged over a disk

For `st:fd116-2:endpoint`. The Hölder estimate of the continuous representative and the mean over
the disk of radius `l⁻¹` bound the supremum by `l^{1/2}‖u‖₄ + l^{-1/2}‖∂u‖₄`, with a numerical
constant for all `l > 0`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.MassiveShear.Endpoint

open Sharp (X)
open Sobolev (Gradient HasWeakGradient)
open Sobolev.Morrey (unitVolume unitVolume_pos holderConstant holderConstant_nonneg exponent)

/-- The numerical constant of the averaged Morrey estimate in the plane. -/
def averageCost : ℝ := max (unitVolume 2 ^ (-(1/4) : ℝ)) (holderConstant 2 4)

theorem averageCost_pos : 0 < averageCost :=
  lt_max_of_lt_left (Real.rpow_pos_of_pos (unitVolume_pos 2) _)

variable {W : Type*} [NormedAddCommGroup W]

/-- A lower bound on a disk of radius `r` costs the factor `(ωr²)^{-1/4}` in the `L⁴` norm. -/
theorem lower_disk {v : X → W} (hv : AEStronglyMeasurable v volume) {x : X} {r : ℝ} (hr : 0 < r)
    {m : ℝ≥0∞} (h : ∀ y ∈ ball x r, m ≤ ‖v y‖ₑ) :
    m ≤ ENNReal.ofReal (unitVolume 2 ^ (-(1/4) : ℝ) * r ^ (-(1/2) : ℝ)) * eLpNorm v 4 volume := by
  have hω := unitVolume_pos 2
  have hb : volume (ball x r) = ENNReal.ofReal (r^2 * unitVolume 2) := by
    rw [Measure.addHaar_ball _ _ hr.le,ENNReal.ofReal_mul (by positivity),unitVolume,
      ofReal_measureReal (measure_ball_lt_top.ne)]
    simp
  have h₁ := pow_mul_meas_ge_le_eLpNorm (p := 4) volume (by norm_num) (by norm_num) hv (m ^ (4:ℝ))
  have hs : ball x r ⊆ {y | m ^ (4:ℝ) ≤ ‖v y‖ₑ ^ (4:ℝ≥0∞).toReal} := fun y hy => by
    simpa using ENNReal.rpow_le_rpow (h y hy) (by norm_num : (0:ℝ) ≤ 4)
  have h₂ : (m ^ (4:ℝ) * ENNReal.ofReal (r^2 * unitVolume 2)) ^ (1/4 : ℝ) ≤
      eLpNorm v 4 volume := by
    refine le_trans ?_ (h₁.trans_eq rfl)
    rw [← hb,show (1 / (4:ℝ≥0∞).toReal) = (1/4 : ℝ) by norm_num]
    exact ENNReal.rpow_le_rpow (mul_le_mul_right (measure_mono hs) _) (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at h₂
  norm_num at h₂
  have hc : (r^2 * unitVolume 2) ^ (1/4 : ℝ) *
      (unitVolume 2 ^ (-(1/4) : ℝ) * r ^ (-(1/2) : ℝ)) = 1 := by
    rw [Real.mul_rpow (by positivity) hω.le,← Real.rpow_natCast,← Real.rpow_mul hr.le]
    calc
      _ = (r ^ (((2:ℕ):ℝ) * (1/4)) * r ^ (-(1/2) : ℝ)) *
          (unitVolume 2 ^ (1/4 : ℝ) * unitVolume 2 ^ (-(1/4) : ℝ)) := by ring
      _ = 1 := by
        rw [← Real.rpow_add hr,← Real.rpow_add hω]
        norm_num
  calc
    m = m * ENNReal.ofReal ((r^2 * unitVolume 2) ^ (1/4 : ℝ)) *
        ENNReal.ofReal (unitVolume 2 ^ (-(1/4) : ℝ) * r ^ (-(1/2) : ℝ)) := by
      rw [mul_assoc,← ENNReal.ofReal_mul (by positivity),hc,ENNReal.ofReal_one,mul_one]
    _ ≤ eLpNorm v 4 volume *
        ENNReal.ofReal (unitVolume 2 ^ (-(1/4) : ℝ) * r ^ (-(1/2) : ℝ)) := by
      refine mul_le_mul_left ?_ _
      simpa using h₂
    _ = _ := mul_comm _ _

variable [NormedSpace ℝ W] [CompleteSpace W] {u : X → W} {g : X → Gradient 2 W}

/-- The averaged Morrey estimate `‖u‖_∞ ≤ C(l^{1/2}‖u‖₄ + l^{-1/2}‖∂u‖₄)`. -/
theorem average (hu : MemLp u 4 volume) (hg : MemLp g 4 volume) (hw : HasWeakGradient ⊤ u g)
    {l : ℝ} (hl : 0 < l) : eLpNorm u ⊤ volume ≤ ENNReal.ofReal averageCost *
      (ENNReal.ofReal (l ^ (1/2 : ℝ)) * eLpNorm u 4 volume +
        ENNReal.ofReal (l ^ (-(1/2) : ℝ)) * eLpNorm g 4 volume) := by
  have hp : ((2 : ℕ) : ℝ) < 4 := by norm_num
  have h₄ : ENNReal.ofReal 4 = 4 := by simp
  obtain ⟨v,hc,he,hv,-⟩ := Sobolev.Morrey.whole hp (by rwa [h₄]) (by rwa [h₄]) hw
  rw [h₄] at hv
  have hH : 0 ≤ holderConstant 2 4 := holderConstant_nonneg hp
  have hx (x : X) : ‖v x‖ₑ ≤ ENNReal.ofReal averageCost *
      (ENNReal.ofReal (l ^ (1/2 : ℝ)) * eLpNorm u 4 volume +
        ENNReal.ofReal (l ^ (-(1/2) : ℝ)) * eLpNorm g 4 volume) := by
    let b := ENNReal.ofReal (holderConstant 2 4 * l ^ (-(1/2) : ℝ)) * eLpNorm g 4 volume
    have hr : 0 < l⁻¹ := inv_pos.mpr hl
    have h₁ : ∀ y ∈ ball x l⁻¹, ‖v x‖ₑ - b ≤ ‖v y‖ₑ := by
      intro y hy
      refine tsub_le_iff_right.mpr ?_
      have h₂ := hv.2 x (mem_univ _) y (mem_univ _)
      have h₃ : ‖x-y‖ ^ exponent 2 4 ≤ l ^ (-(1/2) : ℝ) := by
        rw [show exponent 2 4 = (1/2 : ℝ) by norm_num [exponent],Real.rpow_neg hl.le,
          ← Real.inv_rpow hl.le]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
        rw [mem_ball,dist_comm,dist_eq_norm] at hy
        exact hy.le
      calc
        ‖v x‖ₑ = ‖v y + (v x - v y)‖ₑ := by rw [add_sub_cancel]
        _ ≤ ‖v y‖ₑ + ‖v x - v y‖ₑ := enorm_add_le _ _
        _ ≤ ‖v y‖ₑ + b := by
          refine add_le_add_right (h₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)) _
          exact mul_le_mul_of_nonneg_left h₃ hH
    have h₂ := lower_disk hc.aestronglyMeasurable hr h₁
    rw [eLpNorm_congr_ae he,show (l⁻¹) ^ (-(1/2) : ℝ) = l ^ (1/2 : ℝ) by
      rw [Real.inv_rpow hl.le,Real.rpow_neg hl.le,inv_inv]] at h₂
    have ha : unitVolume 2 ^ (-(1/4) : ℝ) ≤ averageCost := le_max_left _ _
    have hb : holderConstant 2 4 ≤ averageCost := le_max_right _ _
    calc
      ‖v x‖ₑ ≤ (‖v x‖ₑ - b) + b := le_tsub_add
      _ ≤ ENNReal.ofReal (averageCost * l ^ (1/2 : ℝ)) * eLpNorm u 4 volume +
          ENNReal.ofReal (averageCost * l ^ (-(1/2) : ℝ)) * eLpNorm g 4 volume := by
        refine add_le_add (h₂.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        · exact mul_le_mul_of_nonneg_right ha (by positivity)
        · exact mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by
        rw [ENNReal.ofReal_mul averageCost_pos.le,ENNReal.ofReal_mul averageCost_pos.le]
        ring
  rw [← eLpNorm_congr_ae he,eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_enorm_bound (.of_forall hx)

end Curvature.Optical.MassiveShear.Endpoint
