import Curvature.Extension.Radial.ShellBounds
import Curvature.Extension.Radial.LocalIntegral
import Curvature.Extension.Radial.Young

/-!
# Size bounds for a homogeneous kernel

The local integral scales exactly by the gain. The annular supremum
estimate also applies to the zero gain of the highest derivatives.
Neither argument differentiates the kernel, so both apply to its norm.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Radial

variable {K : X → ℂ} {e : ℕ}

theorem scaled_kernel_norm (hK : Homogeneous ((e : ℤ)-3) K) (h0 : K 0 = 0)
    {R : ℝ} (hR : 0 < R) (x : X) :
    ‖K x‖ = R ^ e / R ^ 3 * ‖K (R⁻¹ • x)‖ := by
  by_cases hx : x = 0
  · simp [hx, h0]
  have h := hK R hR (R⁻¹ • x) (smul_ne_zero (inv_pos.mpr hR).ne' hx)
  rw [smul_inv_smul₀ hR.ne', zpow_sub₀ hR.ne', zpow_natCast,
    show R ^ (3 : ℤ) = R ^ (3 : ℕ) by exact zpow_natCast R 3] at h
  rw [h, norm_smul, Real.norm_of_nonneg (by positivity)]

theorem kernel_ball_scale (hK : Homogeneous ((e : ℤ)-3) K) (h0 : K 0 = 0)
    {R : ℝ} (hR : 0 < R) (A : ℝ) :
    (∫ x, ‖(ball (0 : X) (A * R)).indicator K x‖) =
      (∫ x, ‖(ball (0 : X) A).indicator K x‖) * R ^ e := by
  let F (z : X) := ‖(ball (0 : X) A).indicator K z‖
  have he (x : X) : ‖(ball (0 : X) (A * R)).indicator K x‖ =
      R ^ e / R ^ 3 * F (R⁻¹ • x) := by
    have hm : R⁻¹ • x ∈ ball (0 : X) A ↔ x ∈ ball (0 : X) (A * R) := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hR).le, inv_mul_lt_iff₀ hR, mul_comm R]
    unfold F
    by_cases h : x ∈ ball (0 : X) (A * R)
    · rw [indicator_of_mem h, indicator_of_mem (hm.mpr h), scaled_kernel_norm hK h0 hR]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hm.mp h), norm_zero, mul_zero]
  have hdim : Module.finrank ℝ X = 3 := by simp [X, Weighted.X, Sobolev.Domain]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume F hR.le,
    hdim, smul_eq_mul]
  change _ = (∫ x, F x) * R ^ e
  field_simp

theorem kernel_local_bound (hK : Homogeneous ((e : ℤ)-3) K) (h0 : K 0 = 0)
    (hi : ∀ A, IntegrableOn K (ball 0 A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R →
      eLpNorm ((ball (0 : X) (20 * R)).indicator K) 1 volume ≤ ENNReal.ofReal (C * R ^ e) := by
  refine ⟨∫ x, ‖(ball (0 : X) 20).indicator K x‖,
    integral_nonneg fun _ => norm_nonneg _, fun {R} hR => ?_⟩
  have h := (integrable_indicator_iff measurableSet_ball).mpr (hi (20 * R))
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm h,
    kernel_ball_scale hK h0 hR]

theorem kernel_annulus_bound (hK : Homogeneous ((e : ℤ)-3) K) (h0 : K 0 = 0)
    (hc : ContinuousOn K ({0}ᶜ : Set X)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℝ}, 0 < M → ∀ {z : X},
      3 * M / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 * M → ‖K z‖ ≤ C * (M ^ e / M ^ 3) := by
  let A := closedBall (0 : X) 3 \ ball (0 : X) (3/4)
  have hA : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hA' : A ⊆ ({0}ᶜ : Set X) := by
    rintro z hz rfl
    apply hz.2
    exact mem_ball_self (by norm_num)
  obtain ⟨C,hC⟩ := hA.exists_bound_of_continuousOn (hc.mono hA')
  refine ⟨max C 0, le_max_right _ _, fun {M} hM {z} hz => ?_⟩
  have hm : M⁻¹ • z ∈ A := by
    simp only [A, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hM).le, not_lt, inv_mul_le_iff₀ hM, le_inv_mul_iff₀ hM]
    constructor <;> linarith [hz.1, hz.2]
  rw [scaled_kernel_norm hK h0 hM, mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left ((hC _ hm).trans (le_max_left _ _)) (by positivity)

theorem convolve_swap (K f : X → ℂ) (x : X) :
    convolve K f x = ∫ y, K (x-y) * f y := by
  have h := integral_sub_left_eq_self (fun y => K y * f (x-y)) volume x
  simpa only [convolve, sub_sub_cancel] using h.symm

theorem convolve_aestronglyMeasurable {f : X → ℂ} (hK : AEStronglyMeasurable K volume)
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (convolve K f) volume :=
  (hK.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf).integral_prod_right'

end Curvature.Extension.Radial
