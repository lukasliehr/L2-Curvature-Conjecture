import Curvature.Extension.Ball.Density.Radial
import Curvature.Extension.Ball.Density.Array

/-!
# The scalar profile and exact radial derivative norms

The ordered Hessian is measured in the Euclidean product over both
indices. Orthogonality of the radial and tangential vectors yields
the dimension factor without an operator-norm comparison.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Curvature.RadialCutoff

open Sobolev Extension.Ball.Density Extension.Ball.Density.Radial

def χ₀ (t : ℝ) : ℝ := 1 - Real.smoothTransition (2*t - 1/2)

theorem smooth_profile : ContDiff ℝ ∞ χ₀ :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem smooth_deriv : ContDiff ℝ ∞ (deriv χ₀) :=
  (smooth_profile.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'

theorem profile_range (t : ℝ) : χ₀ t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem profile_one {t : ℝ} (ht : t ≤ 1/4) : χ₀ t = 1 := by
  rw [χ₀, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem profile_zero {t : ℝ} (ht : 3/4 ≤ t) : χ₀ t = 0 := by
  rw [χ₀, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem compact_deriv : HasCompactSupport (deriv χ₀) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (1:ℝ)/4) (b := 3/4))
  intro t ht
  rcases not_and_or.mp ht with h|h
  · have he : χ₀ =ᶠ[𝓝 t] fun _ => 1 :=
      (gt_mem_nhds (not_le.mp h)).mono fun _ hy => profile_one hy.le
    rw [he.deriv_eq, deriv_const]
  · have he : χ₀ =ᶠ[𝓝 t] fun _ => 0 :=
      (lt_mem_nhds (not_le.mp h)).mono fun _ hy => profile_zero hy.le
    rw [he.deriv_eq, deriv_const]

def firstSup := ⨆ t, ‖deriv χ₀ t‖
def secondSup := ⨆ t, ‖deriv (deriv χ₀) t‖
def c₀ : ℝ := 1 + (1 + 4 * Real.sqrt 2) * firstSup + secondSup

theorem first_le (t : ℝ) : ‖deriv χ₀ t‖ ≤ firstSup := by
  obtain ⟨C, hC⟩ := compact_deriv.exists_bound_of_continuous smooth_deriv.continuous
  exact le_ciSup (f := fun t => ‖deriv χ₀ t‖) ⟨C, forall_mem_range.mpr hC⟩ _

theorem second_le (t : ℝ) : ‖deriv (deriv χ₀) t‖ ≤ secondSup := by
  obtain ⟨C, hC⟩ := compact_deriv.deriv.exists_bound_of_continuous
    (smooth_deriv.continuous_deriv (by simp))
  exact le_ciSup (f := fun t => ‖deriv (deriv χ₀) t‖) ⟨C, forall_mem_range.mpr hC⟩ _

theorem first_nonneg : 0 ≤ firstSup := (norm_nonneg _).trans (first_le 0)
theorem second_nonneg : 0 ≤ secondSup := (norm_nonneg _).trans (second_le 0)

theorem c₀_ge : 1 ≤ c₀ := by
  have := first_nonneg
  have := second_nonneg
  unfold c₀
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) second_nonneg

theorem first_le_c₀ : firstSup ≤ c₀ := by
  unfold c₀
  nlinarith [mul_nonneg (Real.sqrt_nonneg 2) first_nonneg, second_nonneg]

theorem second_le_c₀ : secondSup + firstSup * (4 * Real.sqrt 2) ≤ c₀ := by
  unfold c₀
  linarith [first_nonneg]

variable {d : ℕ} {x c : Domain d}

private theorem axis_inner (u : Domain d) (i : Fin d) : ⟪u, axis i⟫ = u i := by
  simp [axis, EuclideanSpace.inner_single_right]

theorem radius_gradient (h : x-c ≠ 0) : D₁ (radius c) x = unit c x := by
  ext i
  exact (radius_deriv h _).trans (axis_inner _ _)

theorem radius_hessian (h : x-c ≠ 0) :
    (radius c x * ‖D₂ (radius c) x‖) ^ 2 = (d:ℝ) - 1 := by
  have hs (i : Fin d) :
      ‖D₂ (radius c) x i‖ ^ 2 = ‖fderiv ℝ (unit c) x (axis i)‖ ^ 2 := by
    rw [gradient_norm_sq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖H (radius c) x (axis i) (axis j)‖ ^ 2 = _
    rw [radius_H h, axis_inner, Real.norm_eq_abs, sq_abs]
  have he (i : Fin d) : radius c x ^ 2 * ‖D₂ (radius c) x i‖ ^ 2 = 1 - (unit c x i)^2 := by
    rw [hs, ← mul_pow]
    have hn := norm_split h (axis i)
    rw [norm_axis, one_pow, axis_inner] at hn
    linarith
  rw [mul_pow, gradient_norm_sq, Finset.mul_sum]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← EuclideanSpace.real_norm_sq_eq, unit_norm h, one_pow]

theorem radius_hessian_le (hd : d ≤ 3) (h : x-c ≠ 0) {a : ℝ}
    (ha : 0 < a) (hr : a / 4 ≤ radius c x) :
    ‖D₂ (radius c) x‖ ≤ 4 * Real.sqrt 2 / a := by
  have hl := radius_hessian h
  have hh : radius c x * ‖D₂ (radius c) x‖ ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (hl.trans_le (by linarith [show (d:ℝ) ≤ 3 by exact_mod_cast hd]))
  rw [le_div_iff₀ ha]
  linarith [mul_le_mul_of_nonneg_right hr (norm_nonneg (D₂ (radius c) x))]

end Curvature.RadialCutoff
