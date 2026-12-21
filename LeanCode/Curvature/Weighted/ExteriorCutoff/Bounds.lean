import Curvature.Weighted.ExteriorCutoff.Derivatives

/-!
# Uniform weighted bounds for the two complementary cutoffs

For `st:fd204-1:exterior-cutoff` the two suprema are taken on the
same compact ball at unit scale, independently of the exterior data.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted.ExteriorCutoff

open Sobolev (axis classicalGradient Gradient)
open Elliptic (classicalHessian classicalGradient_smooth)
open FilledMetric (χ χR θR)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {r : ℝ} {x : X}

theorem weight_annulus (hr : 1 ≤ r) (hx : x ∈ annulus r) :
    weight x * r⁻¹ ≤ Real.sqrt 5 := by
  have hp : 0 < r := by linarith
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  apply (sq_le_sq₀ (weight_pos x).le (by positivity)).mp
  rw [weight,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by norm_num)]
  nlinarith [sq_le_sq₀ (norm_nonneg x) (by positivity : 0 ≤ 2*r) |>.mpr hx.2]

theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ x : X,
      weight x * ‖classicalGradient (χR r) x‖ = weight x * ‖classicalGradient (θR r) x‖ ∧
      weight x * ‖classicalGradient (χR r) x‖ ≤ C ∧
      weight x^2 * ‖classicalHessian (χR r) x‖ = weight x^2 * ‖classicalHessian (θR r) x‖ ∧
      weight x^2 * ‖classicalHessian (χR r) x‖ ≤ C := by
  have hg := classicalGradient_smooth FilledMetric.χ_smooth
  have hh := classicalGradient_smooth hg
  have hK := isCompact_closedBall (0:X) 2
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hh.continuous.continuousOn
  let C := max 1 (max (Real.sqrt 5 * A) (5 * B))
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C,hc,fun r hr x => ?_⟩
  have hp : 0 < r := zero_lt_one.trans_le hr
  rw [(complementary r).1,(complementary r).2,Pi.neg_apply,Pi.neg_apply,norm_neg,norm_neg]
  refine ⟨rfl,?_,rfl,?_⟩
  · by_cases hx : x ∈ annulus r
    · have hmem : r⁻¹ • x ∈ Metric.closedBall (0:X) 2 := by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity),
          inv_mul_le_iff₀ hp,mul_comm]
        exact hx.2
      unfold χR
      rw [scaled_gradient FilledMetric.χ_smooth,norm_smul,Real.norm_of_nonneg (by positivity),
        ← mul_assoc]
      exact (mul_le_mul (weight_annulus hr hx) (hA _ hmem) (norm_nonneg _) (by positivity)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [(support hp hx).1,norm_zero,mul_zero]
      exact hc.le
  · by_cases hx : x ∈ annulus r
    · have hmem : r⁻¹ • x ∈ Metric.closedBall (0:X) 2 := by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity),
          inv_mul_le_iff₀ hp,mul_comm]
        exact hx.2
      have hw : (weight x * r⁻¹)^2 ≤ 5 :=
        (pow_le_pow_left₀ (mul_nonneg (weight_pos x).le (by positivity))
          (weight_annulus hr hx) 2).trans_eq (Real.sq_sqrt (by norm_num))
      unfold χR
      rw [scaled_hessian FilledMetric.χ_smooth,norm_smul,Real.norm_of_nonneg (by positivity),
        ← mul_assoc,← mul_pow]
      exact (mul_le_mul hw (hB _ hmem) (norm_nonneg _) (by norm_num)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · rw [(support hp hx).2.1,norm_zero,mul_zero]
      exact hc.le

end Curvature.Weighted.ExteriorCutoff
