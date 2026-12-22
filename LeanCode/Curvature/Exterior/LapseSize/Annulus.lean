import Curvature.Exterior.Scale
import Curvature.Harmonic.Chart

/-!
# The Poisson source on exterior annuli

For `st:fd094-1:lapse-size`, boundedness on the compact core is only
used to obtain membership in L⁶ᐟ⁵. The quantitative estimate uses the
chosen exterior annulus and the global mass alone.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace Curvature.Exterior.LapseSize

open Harmonic (X)

variable {j₀ : ℕ} {x : X} {R K L₀ η C mass : ℝ} {μ : Measure X} {F : X → ℝ}

theorem dyadic_cover (hx : radius j₀ ≤ ‖x‖) : ∃ j ≥ j₀, x ∈ annulus (radius j) := by
  have h : 1 ≤ ‖x‖ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hx
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
  have hle : j₀ ≤ j := by
    by_contra! hlt
    exact hj'.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlt).trans hx)
  rw [pow_succ'] at hj'
  exact ⟨j,hle,hj,hj'.le⟩

theorem source_bound (hc : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hb : ∀ j ≥ j₀, ∀ x ∈ buffer (radius j) 0, F x ≤ L₀^2*η^2/(radius j)^3) :
    ∃ A : ℝ, ∀ x, ‖F x‖ ≤ A := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : X) (radius j₀)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max A (L₀^2*η^2/(radius j₀)^3),fun x => ?_⟩
  rcases le_total ‖x‖ (radius j₀) with hx|hx
  · exact (hA x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  obtain ⟨j,hj,hx⟩ := dyadic_cover hx
  obtain ⟨h₁,h₂,h₃⟩ := nested (radius_pos j).le
  have hr : radius j₀ ≤ radius j := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
  rw [Real.norm_of_nonneg (hn x)]
  exact (hb j hj x (h₃ (h₂ (h₁ hx)))).trans ((div_le_div_of_nonneg_left (by positivity)
    (pow_pos (radius_pos j₀) 3) (pow_le_pow_left₀ (radius_pos j₀).le hr 3)).trans (le_max_right _ _))

/-- No volume bound on the whole slice is needed. -/
theorem source_mem (hc : Continuous F) (hn : ∀ x, 0 ≤ F x) (hi : Integrable F μ)
    (hb : ∀ j ≥ j₀, ∀ x ∈ buffer (radius j) 0, F x ≤ L₀^2*η^2/(radius j)^3) :
    MemLp F (6/5) μ := by
  obtain ⟨A,hA⟩ := source_bound hc hn hb
  apply (integrable_norm_rpow_iff hi.1 (by norm_num : (6/5:ℝ≥0∞) ≠ 0) (by finiteness)).mp
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  refine (hi.norm.mul_const (A ^ (1/5:ℝ))).mono'
    (hc.norm.measurable.pow_const _).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    show (6/5:ℝ) = 1 + 1/5 by norm_num,
    Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one (by norm_num),Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hA x) (by norm_num))
    (norm_nonneg _)

theorem ball_subset (hx : x ∈ buffer R 1) : ball x (R/64) ⊆ buffer R 0 := by
  intro y hy
  have h := abs_lt.mp ((abs_norm_sub_norm_le y x).trans_lt (mem_ball_iff_norm.mp hy))
  norm_num [buffer] at hx ⊢
  constructor <;> linarith

theorem numerical (hC : 0 ≤ C) (hR : 0 < R) (hm : mass ≤ (K*η)^2) :
    C*((R/64)^2*(L₀^2*η^2/R^3)+mass/(R/64)) ≤
      C*((1/64)^2*L₀^2+64*K^2)*(η^2/R) := by
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right hm (by positivity))) hC).trans_eq ?_
  field_simp

theorem constant_pos (hC : 0 < C) (hK : 1 ≤ K) (L₀ : ℝ) :
    0 < C*((1/64)^2*L₀^2+64*K^2) := by positivity

end Curvature.Exterior.LapseSize
