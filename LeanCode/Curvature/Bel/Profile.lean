import Curvature.Bel.Cutoff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A one-sided cutoff of unit mass

Part 4, `st:fd021-1:profile`. The two plateaux include their endpoints.
The derivative has compact support strictly to the left of the origin,
and its Lebesgue integral is one.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Bel.Cuts

structure Profile where
  θ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ θ
  nonneg : ∀ z, 0 ≤ θ z
  le_one : ∀ z, θ z ≤ 1
  zero : ∀ {z}, z ≤ -1 → θ z = 0
  one : ∀ {z}, -(1 / 2) ≤ z → θ z = 1
  deriv_nonneg : ∀ z, 0 ≤ deriv θ z
  deriv_support : tsupport (deriv θ) ⊆ Icc (-1) (-(1 / 2))
  integral : (∫ z, deriv θ z) = 1

namespace Profile

variable (P : Profile)

theorem continuous_deriv : Continuous (deriv P.θ) := P.smooth.continuous_deriv (by simp)

theorem deriv_eq_zero {z : ℝ} (hz : z ∉ Icc (-1:ℝ) (-(1 / 2))) : deriv P.θ z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hz (P.deriv_support h))

theorem integrable : Integrable (deriv P.θ) :=
  P.continuous_deriv.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) P.deriv_support)

private def step (z : ℝ) : ℝ := Real.smoothTransition (2 * z + 2)

private theorem step_smooth : ContDiff ℝ ∞ step :=
  Cutoff.smooth_transition.1.comp (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ => 2 * z + 2))

private theorem step_zero {z : ℝ} (h : z ≤ -1) : step z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem step_one {z : ℝ} (h : -(1 / 2) ≤ z) : step z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem step_deriv_zero (z : ℝ) (hz : z ∉ Icc (-1:ℝ) (-(1 / 2))) :
    deriv step z = 0 := by
  rcases not_and_or.mp hz with h | h
  · have he : step =ᶠ[𝓝 z] fun _ => 0 :=
      eventually_of_mem (gt_mem_nhds (not_le.mp h)) fun _ h' => step_zero h'.le
    rw [he.deriv_eq, deriv_const]
  · have he : step =ᶠ[𝓝 z] fun _ => 1 :=
      eventually_of_mem (lt_mem_nhds (not_le.mp h)) fun _ h' => step_one h'.le
    rw [he.deriv_eq, deriv_const]

private theorem step_integral : (∫ z, deriv step z) = 1 := by
  have h : (-1:ℝ) ≤ -(1 / 2) := by norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero step_deriv_zero,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_deriv_eq_sub
      (fun z _ => step_smooth.differentiable (by simp) z)
      ((step_smooth.continuous_deriv (by simp)).intervalIntegrable _ _),
    step_one le_rfl, step_zero le_rfl, sub_zero]

/-- Affine rescaling places the full transition on [-1, -1/2]. -/
def standard : Profile where
  θ := step
  smooth := step_smooth
  nonneg z := Real.smoothTransition.nonneg _
  le_one z := Real.smoothTransition.le_one _
  zero := step_zero
  one := step_one
  deriv_nonneg _ :=
    (show Monotone step from fun _ _ h => Real.smoothTransition.monotone
      (add_le_add_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) _)).deriv_nonneg
  deriv_support := closure_minimal
    (fun z hz => by_contra fun h => hz (step_deriv_zero z h)) isClosed_Icc
  integral := step_integral

end Profile
end Curvature.Bel.Cuts
