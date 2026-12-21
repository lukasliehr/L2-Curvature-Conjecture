import Curvature.Weighted.ExteriorCutoff.Bounds
import Curvature.Extension.Ball.Density.Pointwise
import Curvature.Weighted.EllipticNorms

/-!
# Multiplication by the exterior cutoff

For `st:fd204-1:exterior-cutoff` the pointwise product rule uses the
exact Hilbert norms of the first and second ordered derivative arrays.
The factor two counts the two mixed terms.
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

open Extension.Ball.Density (D₁ D₂ D₁_smul_bound D₂_smul_bound H_apply)

def cut (r : ℝ) (f : X → E) := χR r • f

theorem cut_zero (hr : 0 < r) (hx : ‖x‖ < r) : cut r f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  rw [cut,Pi.smul_apply',inner hr (le_of_lt hy),zero_smul]

theorem cut_smooth (hr : 1 < r) (hf : ContDiffOn ℝ ∞ f (exterior 1)) :
    ContDiff ℝ ∞ (cut r f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ exterior 1
  · exact (FilledMetric.χR_smooth r).contDiffAt.smul (hf.contDiffAt
      ((exterior 1).isOpen.mem_nhds hx))
  exact contDiffAt_const.congr_of_eventuallyEq
    (cut_zero (zero_lt_one.trans hr) ((le_of_not_gt hx).trans_lt hr))

theorem D₁_smooth {Ω : Region} (hf : ContDiffOn ℝ ∞ f Ω) : ContDiffOn ℝ ∞ (D₁ f) Ω := by
  apply Ω.isOpen.contDiffOn_iff.mpr
  intro y hy
  apply (contDiffAt_piLp 2).mpr
  intro i
  exact ((hf.contDiffAt (Ω.isOpen.mem_nhds hy)).fderiv_right
    (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiffAt_const

theorem hessian_at (hf : ContDiffAt ℝ ∞ f x) : classicalHessian f x = D₂ f x := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  have hd : DifferentiableAt ℝ (classicalGradient f) x := by
    apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
    exact (contDiffAt_piLp 2).mpr fun _ =>
      (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply contDiffAt_const
  have he := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (classicalGradient f x) j).comp x hd.hasFDerivAt
  exact (DFunLike.congr_fun he.fderiv (axis i)).symm.trans (H_apply hf (axis i) (axis j))

theorem cut_off (hr : 1 < r) (hf : ContDiffOn ℝ ∞ f (exterior 1)) (hx : x ∉ exterior 1) :
    cut r f x = 0 ∧ D₁ (cut r f) x = 0 ∧ D₂ (cut r f) x = 0 := by
  have hh := cut_zero (f := f) (zero_lt_one.trans hr) ((le_of_not_gt hx).trans_lt hr)
  have he := constant_derivatives hh
  exact ⟨hh.eq_of_nhds,he.1,(hessian_at (cut_smooth hr hf).contDiffAt).symm.trans he.2⟩

theorem norm_cut (r : ℝ) (f : X → E) (x : X) : ‖cut r f x‖ ≤ ‖f x‖ := by
  have hh : χR r x ∈ Icc (0:ℝ) 1 := FilledMetric.χ_range _
  rw [cut,Pi.smul_apply',norm_smul,Real.norm_of_nonneg hh.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hh.2

theorem first_product (hf : ContDiffAt ℝ ∞ f x) (r : ℝ) :
    ‖D₁ (cut r f) x‖ ≤ ‖D₁ f x‖ + ‖classicalGradient (χR r) x‖ * ‖f x‖ := by
  have hh : χR r x ∈ Icc (0:ℝ) 1 := FilledMetric.χ_range _
  apply (D₁_smul_bound (FilledMetric.χR_smooth r).contDiffAt hf).trans
  rw [Real.norm_of_nonneg hh.1]
  exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hh.2) _

theorem second_product (hf : ContDiffAt ℝ ∞ f x) (r : ℝ) :
    ‖D₂ (cut r f) x‖ ≤ ‖D₂ f x‖ + 2 * ‖classicalGradient (χR r) x‖ * ‖D₁ f x‖ +
      ‖classicalHessian (χR r) x‖ * ‖f x‖ := by
  have hh : χR r x ∈ Icc (0:ℝ) 1 := FilledMetric.χ_range _
  apply (D₂_smul_bound (FilledMetric.χR_smooth r).contDiffAt hf).trans
  rw [Real.norm_of_nonneg hh.1,hessian_at (FilledMetric.χR_smooth r).contDiffAt]
  exact add_le_add (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hh.2) le_rfl) le_rfl

end Curvature.Weighted.ExteriorCutoff
