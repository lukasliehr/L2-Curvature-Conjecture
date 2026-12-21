import Curvature.Weighted.Elliptic.Critical.Outer.Basic
import Curvature.Measure.BallVolume

/-!
# Uniform estimates for the scaled truncation

For Step 3 of `sc:weighted-elliptic:scalar-critical`, the first
weighted derivative is bounded pointwise. The second derivative
with the same radial weight has a common L³ bound, since the
support has volume of order L³ while the remaining factor is L⁻¹.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.Outer
open Extension.Ball.Density (D₁ D₂ D₁_continuous D₂_continuous)
open ExteriorCutoff (constant_derivatives scaled_gradient scaled_hessian hessian_at)

variable {L : ℝ} {x : X}

theorem scaled_first (L : ℝ) (x : X) :
    D₁ (outerCut L) x = L⁻¹ • D₁ (outerCut 1) (L⁻¹ • x) := by
  have he : outerCut L = fun y => outerCut 1 (L⁻¹ • y) := by
    funext y; simp [outerCut]
  rw [he]
  exact congrFun (scaled_gradient (outerCut_smooth 1) L⁻¹) x

theorem scaled_second (L : ℝ) (x : X) :
    D₂ (outerCut L) x = L⁻¹ ^ 2 • D₂ (outerCut 1) (L⁻¹ • x) := by
  have he : outerCut L = fun y => outerCut 1 (L⁻¹ • y) := by
    funext y; simp [outerCut]
  rw [← hessian_at (outerCut_smooth L).contDiffAt,← hessian_at (outerCut_smooth 1).contDiffAt,he,
    scaled_hessian (outerCut_smooth 1)]

theorem vanished (hL : 0 < L) (hx : ‖x‖ ∉ Icc (5*L/4) (2*L)) :
    D₁ (outerCut L) x = 0 ∧ D₂ (outerCut L) x = 0 := by
  have he : ∃ c, outerCut L =ᶠ[𝓝 x] fun _ => c := by
    rcases lt_or_ge ‖x‖ (5*L/4) with h|h
    · exact ⟨1,(continuous_norm.continuousAt.eventually (Iio_mem_nhds h)).mono fun _ ht =>
        outerCut_one hL ht.le⟩
    · have h' : 2*L < ‖x‖ := lt_of_not_ge (fun hh => hx ⟨h,hh⟩)
      exact ⟨0,(continuous_norm.continuousAt.eventually (Ioi_mem_nhds h')).mono fun _ ht =>
        outerCut_zero hL ht.le⟩
  obtain ⟨c,hc⟩ := he
  rw [← hessian_at (outerCut_smooth L).contDiffAt]
  exact constant_derivatives hc

private theorem unit_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ Metric.closedBall (0:X) 2,
      ‖D₁ (outerCut 1) x‖ ≤ B ∧ ‖D₂ (outerCut 1) x‖ ≤ B := by
  have hs := outerCut_smooth 1
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:X) 2).exists_bound_of_continuousOn
    (D₁_continuous hs).continuousOn
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:X) 2).exists_bound_of_continuousOn
    (D₂_continuous hs).continuousOn
  exact ⟨max 1 (max C D),le_max_left _ _,fun x hx =>
    ⟨(hC x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (hD x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

def unitCost := unit_bound.choose

theorem unitCost_pos : 0 < unitCost := zero_lt_one.trans_le unit_bound.choose_spec.1

theorem weighted (hL : 1 ≤ L) (x : X) :
    weight x * ‖D₁ (outerCut L) x‖ ≤ 3 * unitCost ∧
    weight x * ‖D₂ (outerCut L) x‖ ≤ 3 * unitCost * L⁻¹ := by
  have hp := zero_lt_one.trans_le hL
  have hu := unitCost_pos
  by_cases hx : ‖x‖ ∈ Icc (5*L/4) (2*L)
  · have hm : L⁻¹ • x ∈ Metric.closedBall (0:X) 2 := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hp,mul_comm]
      exact hx.2
    have hh : weight x * L⁻¹ ≤ 3 := by
      rw [← div_eq_mul_inv,div_le_iff₀ hp,weight,Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      nlinarith [(sq_le_sq₀ (norm_nonneg x) (by positivity : 0 ≤ 2*L)).mpr hx.2]
    obtain ⟨h₁,h₂⟩ := unit_bound.choose_spec.2 _ hm
    rw [scaled_first,scaled_second,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    constructor
    · rw [← mul_assoc]
      exact mul_le_mul hh h₁ (norm_nonneg _) (by norm_num)
    · rw [show ∀ z : ℝ, weight x * (L⁻¹ ^ 2 * z) = weight x * L⁻¹ * z * L⁻¹ by intro z; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hh h₂ (norm_nonneg _) (by norm_num)) (by positivity)
  · rw [(vanished hp hx).1,(vanished hp hx).2,norm_zero,norm_zero,mul_zero]
    constructor <;> positivity

def secondCost := ENNReal.ofReal (3 * unitCost) * (ENNReal.ofReal (unitBallVolume 3) ^ (1/3:ℝ) * 3)

theorem secondCost_finite : secondCost < ⊤ := by unfold secondCost; finiteness

theorem second_three (hL : 1 ≤ L) :
    eLpNorm (fun x => weight x * ‖D₂ (outerCut L) x‖) 3 volume ≤ secondCost := by
  have hp := zero_lt_one.trans_le hL
  have hu := unitCost_pos
  let S := Metric.ball (0:X) (3*L)
  let c := 3 * unitCost * L⁻¹
  have h : ∀ x : X, ‖weight x * ‖D₂ (outerCut L) x‖‖ ≤ S.indicator (fun _ => c) x := by
    intro x
    rw [Real.norm_of_nonneg (mul_nonneg (weight_pos _).le (norm_nonneg _))]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact (weighted hL x).2
    · have hh : ‖x‖ ∉ Icc (5*L/4) (2*L) := by
        intro h'
        apply hx
        rw [show S = _ from rfl,Metric.mem_ball,dist_zero_right]
        linarith [h'.2]
      rw [indicator_of_notMem hx,(vanished hp hh).2,norm_zero,mul_zero]
  refine (eLpNorm_mono_real h).trans_eq ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (show MeasurableSet S from measurableSet_ball),
    eLpNorm_const' _ (by norm_num : (3:ℝ≥0∞) ≠ 0) (by simp),Measure.restrict_apply_univ,
    ENNReal.toReal_ofNat,Real.enorm_of_nonneg (show 0 ≤ c by unfold c; positivity)]
  have he : volume S = ENNReal.ofReal (unitBallVolume 3) * ENNReal.ofReal (3*L) ^ 3 := by
    rw [(ball_volume_two_three (Or.inr rfl) (0:X) (3*L)).1,max_eq_left (by positivity),
      ENNReal.ofReal_mul' (by positivity),ENNReal.ofReal_pow (by positivity)]
  have hpow (a : ℝ≥0∞) : (a ^ 3) ^ (1/3:ℝ) = a := by
    rw [← ENNReal.rpow_natCast,one_div,Nat.cast_ofNat,ENNReal.rpow_rpow_inv (by norm_num)]
  unfold c
  rw [he,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),hpow,ENNReal.ofReal_mul
      (by positivity : 0 ≤ 3 * unitCost),ENNReal.ofReal_inv_of_pos hp,
      ENNReal.ofReal_mul (q := L) (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_ofNat,secondCost]
  rw [show ∀ a b t : ℝ≥0∞, a * t⁻¹ * (b * (3 * t)) = a * (b * 3) * (t⁻¹ * t) by
    intros; ring,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,mul_one]

end Curvature.Weighted.Elliptic.Outer
