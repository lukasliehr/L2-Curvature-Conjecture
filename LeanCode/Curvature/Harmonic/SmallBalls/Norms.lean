import Curvature.Harmonic.SmallBalls.Constants
import Curvature.Harmonic.SmallBalls.Dilation

/-!
# Ordered weak norms on the prescribed ball

For `st:nonlinear:all-centers:small-balls`, restrict the buffered
bounds to the physical ball of radius rL before dilation. This gives
both ordered Sobolev estimates without extending through the boundary
of the chart.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.SmallBalls

open FixedChart (measure)
open MetricChange (ballPower ballPower_nonneg)
open ExteriorChart (hnorm hnorm_one_sq hnorm_eq_hSize)
open Extension.Ball.Density (D₁ D₂)
open Sobolev.Ball (region)
open Buffered (G₀ K₀ D₀)

variable {r L ε ρ P : ℝ} {G K G' K' : Field}

private theorem six_two (G : Field) (hs : ContDiffOn ℝ ∞ G (ball 0 L)) :
    eLpNorm (D₁ G) 2 (measure 0 L) ≤ ENNReal.ofReal (ballPower L (1/3)) *
      eLpNorm (D₁ G) 6 (measure 0 L) := by
  have hm := (Buffered.first_continuous isOpen_ball hs).norm.aestronglyMeasurable
    (μ := volume) measurableSet_ball
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2:ℝ≥0∞) ≤ 6) hm
  rw [eLpNorm_norm, eLpNorm_norm, show 1 / (2:ℝ≥0∞).toReal - 1 / (6:ℝ≥0∞).toReal = 1/3 by norm_num] at h
  rw [mul_comm]
  exact h.trans (mul_le_mul_right (MetricChange.measure_power (Subset.refl _) (by norm_num)) _)

private theorem ordered_one (K : Field) (hs : ContDiffOn ℝ ∞ K (ball 0 L)) :
    hnorm (region 0 L) 1 K ≤ eLpNorm K 2 (measure 0 L) + eLpNorm (D₁ K) 2 (measure 0 L) := by
  apply Weighted.le_of_sq_eNorm
  rw [hnorm_one_sq (Ω := region 0 L) hs, add_sq]
  exact add_le_add (le_add_right le_rfl) le_rfl

private theorem ordered_two (G : Field) (hs : ContDiffOn ℝ ∞ G (ball 0 L))
    (hc : ∀ y ∈ ball (0 : X) L, ‖G y - 1‖ ≤ 2 * ε) :
    hnorm (region 0 L) 2 (G - 1) ≤
      ENNReal.ofReal (ballPower L (1/2)) * ENNReal.ofReal (2*ε) +
      ENNReal.ofReal (max 1 (ballPower L (1/3))) *
        (eLpNorm (D₁ G) 6 (measure 0 L) + eLpNorm (D₂ G) 2 (measure 0 L)) := by
  have hs' : ContDiffOn ℝ ∞ (G-1) (region 0 L) := hs.sub contDiffOn_const
  rw [hnorm_eq_hSize hs', ← Finish.h2_eq_hSize (region 0 L).isOpen hs']
  refine (Finish.h2_le_sum _ _).trans ?_
  rw [Finish.D₁_sub_one, Finish.D₂_sub_one, add_assoc, mul_add]
  refine add_le_add (MetricChange.constant_two (Subset.refl (ball (0:X) L)) hc measurableSet_ball)
    (add_le_add ((six_two G hs).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)) ?_)
  apply le_mul_of_one_le_left zero_le
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

theorem ordered_bound (hr : 0 < r) (he : 0 < ε) (hρ : 0 < ρ) (hP : 0 ≤ P)
    (hb : r * L ≤ ρ/4)
    (hG : ContDiffOn ℝ ∞ G' (ball 0 L)) (hK : ContDiffOn ℝ ∞ K' (ball 0 L))
    (hc : ∀ y ∈ ball (0:X) L, ‖G' y - 1‖ ≤ 2*ε)
    (hg : EqOn G' (fun y : X => G (r • y)) (ball 0 L))
    (hk : EqOn K' (fun y : X => r • K (r • y)) (ball 0 L))
    (h₁ : eLpNorm (D₁ G) 6 (measure 0 (ρ/4)) + eLpNorm (D₂ G) 2 (measure 0 (ρ/2)) ≤
      ENNReal.ofReal (G₀ ε ρ))
    (h₂ : eLpNorm K 4 (measure 0 (ρ/4)) ≤ ENNReal.ofReal (K₀ P))
    (h₃ : eLpNorm (D₁ K) 2 (measure 0 (ρ/4)) ≤ ENNReal.ofReal (D₀ ε ρ P)) :
    hnorm (region 0 L) 2 (G'-1) + hnorm (region 0 L) 1 K' ≤
      ENNReal.ofReal (ballPower L (1/2) * (2*ε) + √r * A₀ ε ρ P L + r^(1/4:ℝ) * H₀ P L) := by
  have hμ : measure 0 (r*L) ≤ measure 0 (ρ/4) :=
    Measure.restrict_mono_set _ (ball_subset_ball hb)
  have hμ' : measure 0 (r*L) ≤ measure 0 (ρ/2) :=
    Measure.restrict_mono_set _ (ball_subset_ball (by linarith))
  have hg' : eLpNorm (D₁ G') 6 (measure 0 L) + eLpNorm (D₂ G') 2 (measure 0 L) ≤
      ENNReal.ofReal (√r * G₀ ε ρ) := by
    rw [first_scaled hr hg, second_scaled hr hg, ← mul_add, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right ((add_le_add (eLpNorm_mono_measure _ hμ)
      (eLpNorm_mono_measure _ hμ')).trans h₁) _
  obtain ⟨hkv,hkd⟩ := tensor_scaled hr hk
  have hk' : eLpNorm K' 2 (measure 0 L) ≤
      ENNReal.ofReal (r^(1/4:ℝ) * K₀ P * ballPower L (1/4)) := by
    apply MetricChange.four_two (by unfold K₀; positivity) (Subset.refl _)
      (hK.continuousOn.aestronglyMeasurable measurableSet_ball)
    rw [hkv, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right ((eLpNorm_mono_measure _ hμ).trans h₂) _
  have hd : eLpNorm (D₁ K') 2 (measure 0 L) ≤ ENNReal.ofReal (√r * D₀ ε ρ P) := by
    rw [hkd, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right ((eLpNorm_mono_measure _ hμ).trans h₃) _
  refine (add_le_add (ordered_two G' hG hc) (ordered_one K' hK)).trans
    ((add_le_add (add_le_add le_rfl (mul_le_mul_right hg' _)) (add_le_add hk' hd)).trans_eq ?_)
  have hg₀ := G_nonneg he hρ
  have hd₀ := D_nonneg he hρ hP
  have hk₀ : 0 ≤ K₀ P := by unfold K₀; positivity
  have hh := ballPower_nonneg L (1/2)
  have hh' := ballPower_nonneg L (1/4)
  rw [← ENNReal.ofReal_mul hh, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by unfold A₀ H₀; ring)

end Curvature.Harmonic.SmallBalls
