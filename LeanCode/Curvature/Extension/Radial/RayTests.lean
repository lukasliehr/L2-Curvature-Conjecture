import Curvature.Extension.Radial.RayPairing
import Curvature.Measure.Mollifier.Classical

/-!
# Compact tests along a positive ray

The same terminal time can be used for every derivative of the test along
the ray. The zero endpoint contributes its value. This accounts for the
minus sign in the third-order formula.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Distributions

noncomputable section

namespace Curvature.Extension.Radial

open Sobolev

variable {h : X → ℝ} {d : Dir} {z : X}

theorem directional_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} (vs : List X) : tsupport (directional vs f) ⊆ tsupport f := by
  induction vs with
  | nil => exact subset_rfl
  | cons v vs ih =>
    rw [directional]
    exact (tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := directional vs f) v).trans ih

theorem directional_compact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} (hk : HasCompactSupport f) (vs : List X) :
    HasCompactSupport (directional vs f) :=
  (show IsCompact (tsupport f) from hk).of_isClosed_subset (isClosed_tsupport _)
    (directional_support vs)

theorem partial₁_smooth (hh : ContDiff ℝ ∞ h) (i : Spatial) : ContDiff ℝ ∞ (partial₁ i h) :=
  directional_contDiff hh [basisVector i]

theorem partial₂_smooth (hh : ContDiff ℝ ∞ h) (i j : Spatial) : ContDiff ℝ ∞ (partial₂ i j h) :=
  directional_contDiff hh [basisVector i, basisVector j]

theorem ray_derivative (hh : ContDiff ℝ ∞ h) (vs : List X) (z : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => directional vs h (s • z)) (directional (z :: vs) h (t • z)) t := by
  have he : HasDerivAt (fun s : ℝ => s • z) z t := by simpa using (hasDerivAt_id' t).smul_const z
  exact ((directional_contDiff hh vs).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t he

theorem ray_last_time (hk : HasCompactSupport h) :
    ∃ T : ℝ, 0 < T ∧ ∀ (z : X), 7 / 8 ≤ ‖z‖ → ∀ t : ℝ, T ≤ t →
      ∀ vs, directional vs h (t • z) = 0 := by
  obtain ⟨R, hr, hR⟩ := Sobolev.exists_support_radius hk
  refine ⟨2 * R, by positivity, ?_⟩
  intro z hz t ht vs
  apply image_eq_zero_of_notMem_tsupport
  intro he
  have H := mem_closedBall_zero_iff.mp (hR (directional_support vs he))
  rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ t)] at H
  nlinarith

theorem positive_ray_interval {T : ℝ} (ht : 0 < T) {f : ℝ → ℝ}
    (he : ∀ t : ℝ, T ≤ t → f t = 0) : (∫ t in Ioi (0 : ℝ), f t) = ∫ t in (0 : ℝ)..T, f t := by
  rw [intervalIntegral.integral_of_le ht.le]
  have H := integral_indicator (μ := positiveLine) (f := f) (measurableSet_Ioc (a := 0) (b := T))
  rw [positiveLine, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self] at H
  rw [← H]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht'
  by_cases h : t ≤ T
  · exact (indicator_of_mem (show t ∈ Ioc 0 T from ⟨ht', h⟩) f).symm
  rw [indicator_of_notMem (show t ∉ Ioc 0 T from fun hg => h hg.2)]
  exact he t (le_of_not_ge h)

theorem ray_two_three (hh : ContDiff ℝ ∞ h) (hk : HasCompactSupport h) (hz : 7 / 8 ≤ ‖z‖) :
    (∫ t in Ioi (0 : ℝ), t * directional [z,z] h (t • z)) = h 0 ∧
    (∫ t in Ioi (0 : ℝ), t^2 * directional [z,z,z] h (t • z)) = -2 * h 0 := by
  obtain ⟨T, ht, hzero⟩ := ray_last_time hk
  let f (vs) (t : ℝ) := directional vs h (t • z)
  have hc (vs) : Continuous (f vs) :=
    (directional_contDiff hh vs).continuous.comp (continuous_id.smul continuous_const)
  have hd (vs) (t : ℝ) : HasDerivAt (f vs) (f (z :: vs) t) t := ray_derivative hh vs z t
  have h₀ : (∫ t in (0 : ℝ)..T, f [z] t) = -h 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le (hc []).continuousOn
      (fun t _ => (hd [] t).hasDerivWithinAt)
      ((hc [z]).intervalIntegrable _ _)]
    simp [f, hzero z hz T le_rfl, directional]
  have h₁ : (∫ t in (0 : ℝ)..T, t * f [z,z] t) = h 0 := by
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := id) (u' := fun _ => 1) (v := f [z]) (v' := f [z,z])
      (a := 0) (b := T) continuous_id.continuousOn (hc _).continuousOn
      (fun t _ => hasDerivAt_id t) (fun t _ => hd [z] t)
      (continuous_const.intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)
    have hlast : f [z] T = 0 := hzero z hz T le_rfl _
    simpa [hlast, h₀] using H
  have h₂ : (∫ t in (0 : ℝ)..T, t^2 * f [z,z,z] t) = -2 * h 0 := by
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun t => t^2) (u' := fun t => 2 * t) (v := f [z,z]) (v' := f [z,z,z])
      (a := 0) (b := T) (continuous_id.pow 2).continuousOn (hc _).continuousOn
      (fun t _ => by simpa using hasDerivAt_pow 2 t) (fun t _ => hd [z,z] t)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)
    have hlast : f [z,z] T = 0 := hzero z hz T le_rfl _
    simp only [hlast, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, mul_assoc,
      intervalIntegral.integral_const_mul, h₁, zero_sub, neg_mul] at H ⊢
    exact H
  constructor
  · exact (positive_ray_interval ht (fun t h => by rw [hzero z hz t h, mul_zero])).trans h₁
  · exact (positive_ray_interval ht (fun t h => by rw [hzero z hz t h, mul_zero])).trans h₂

end Curvature.Extension.Radial
