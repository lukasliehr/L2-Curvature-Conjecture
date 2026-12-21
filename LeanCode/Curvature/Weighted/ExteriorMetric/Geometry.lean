import Curvature.Weighted.Products.Rescale

/-!
# A unit ball for points arbitrarily close to the finite end

For `st:fm208-1:exterior-metric`, the centre lies on the sphere of
radius two. The rescaled exterior point lies strictly inside the ball,
even as the original point approaches the inner sphere.
-/

open Set Metric
open scoped Real
noncomputable section

namespace Curvature.Weighted.ExteriorMetric

private theorem unit_ball {z : X} (hl : 1 < ‖z‖) (hu : ‖z‖ < 2) :
    ∃ c : X, ‖c‖ = 2 ∧ z ∈ Metric.ball c 1 := by
  have hp := zero_lt_one.trans hl
  refine ⟨(2 / ‖z‖) • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne']
  · have he : z - (2 / ‖z‖) • z = (1 - 2 / ‖z‖) • z := by rw [sub_smul, one_smul]
    rw [mem_ball, dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr ((one_lt_div hp).mpr hu)), neg_mul, sub_mul, one_mul,
      div_mul_cancel₀ _ hp.ne']
    linarith

theorem unit_cover {R : ℝ} (hR : 1 ≤ R) {y : X} (hy : y ∈ exterior R) :
    ∃ (r : ℝ) (c z : X), 0 < r ∧ r • z = y ∧ z ∈ Metric.ball c 1 ∧
      MapsTo (fun v : X => r • v) (closedBall c 1) (exterior R) ∧
      ∀ v ∈ closedBall c 1, r ≤ weight (r • v) ∧ weight (r • v) ≤ 4 * r := by
  change R < ‖y‖ at hy
  let r := (R + ‖y‖) / 2
  have hr : R < r := by unfold r; linarith
  have hp := (zero_lt_one.trans_le hR).trans hr
  let z := r⁻¹ • y
  have hz : ‖z‖ = r⁻¹ * ‖y‖ := by unfold z; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hl : 1 < ‖z‖ := by rw [hz, lt_inv_mul_iff₀ hp]; unfold r; linarith
  have hu : ‖z‖ < 2 := by rw [hz, inv_mul_lt_iff₀ hp]; unfold r; linarith
  obtain ⟨c, hc, hm⟩ := unit_ball hl hu
  have hb (v : X) (hv : v ∈ closedBall c 1) : r ≤ ‖r • v‖ ∧ ‖r • v‖ ≤ 3 * r := by
    have hh := abs_le.mp ((abs_norm_sub_norm_le v c).trans (mem_closedBall.mp hv))
    rw [norm_smul, Real.norm_of_nonneg hp.le]
    constructor
    · exact le_mul_of_one_le_right hp.le (by linarith [hh.1])
    · rw [mul_comm (3:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [hh.2]) hp.le
  refine ⟨r, c, z, hp, smul_inv_smul₀ hp.ne' y, hm, fun v hv => hr.trans_le (hb v hv).1, ?_⟩
  intro v hv
  exact ⟨(hb v hv).1.trans (norm_le_weight _), (weight_le_one_add _).trans (by linarith [(hb v hv).2])⟩

end Curvature.Weighted.ExteriorMetric
