import Curvature.Weighted.Elliptic.Recovery.Coefficient

/-!
# Directional derivative bound for the principal matrix

For `sc:weighted-elliptic:local-recovery`, differentiate the determinant
before inserting an arbitrary direction. With the Frobenius norm this
gives the dimension-three bound 3Λ⁴M₁ for the differential of q.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix Matrix.Norms.Frobenius
open scoped Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic

open RicciCoordinates (Mat density)
open Sobolev (classicalGradient)

namespace Recovery
variable {U V : Region} {K : Set X} {g : X → Mat 3} {Z f u : X → ℝ} {Λ M₁ M₀ : ℝ}
variable {x : X}

theorem density_derivative (hg : Geometric.Metric U g) (hx : x ∈ U) (v : X) :
    fderiv ℝ (density g) x v =
      (density g x / 2) * ((g x)⁻¹ * fderiv ℝ g x v).trace := by
  have hp := hg.one.density_pos hx
  have hd := (hg.density_smooth.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he : (fun y => density g y * density g y) =ᶠ[𝓝 x] fun y => (g y).det := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact Real.mul_self_sqrt (hg.positive y hy).det_pos.le
  have hh := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_fun_mul hd hd,add_apply,smul_apply,smul_eq_mul,
    MatrixBounds.det_derivative (hg.one.diff hx) (hg.positive x hx).det_pos.ne',
    ← he.eq_of_nhds] at hh
  apply mul_left_cancel₀ hp.ne'
  linear_combination hh / 2

theorem principal_derivative (hg : Geometric.Metric U g) (hx : x ∈ U) (v : X) :
    fderiv ℝ (Geometric.principal g) x v =
      density g x • (-(g x)⁻¹ * fderiv ℝ g x v * (g x)⁻¹) +
      (density g x / 2 * ((g x)⁻¹ * fderiv ℝ g x v).trace) • (g x)⁻¹ := by
  have hd := (hg.density_smooth.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hi := (hg.one.inverse_regular.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  refine (DFunLike.congr_fun (fderiv_fun_smul hd hi) v).trans ?_
  change density g x • (fderiv ℝ (fun y => (g y)⁻¹) x v) +
    fderiv ℝ (density g) x v • (g x)⁻¹ = _
  rw [MatrixBounds.inverse_derivative (hg.one.diff hx)
      (hg.positive x hx).det_pos.ne',density_derivative hg hx]

private theorem arithmetic (Λ w t : ℝ) (hw : 0 ≤ w) (ht : 0 ≤ t) (h : w ≤ Λ^2) :
    w*(Λ^2*t) + (w/2*(√3*Λ*t))*(√3*Λ) ≤ 3*Λ^4*t := by
  calc
    _ = (1 + (√3)^2/2)*w*(Λ^2*t) := by ring
    _ ≤ 3 * Λ^2 * (Λ^2*t) := by
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by norm_num) h hw (by norm_num)) (by positivity)
    _ = _ := by ring

theorem derivative_bound (hg : Geometric.Metric U g) (hx : x ∈ U) (hΛ : 1 ≤ Λ)
    (hc : ∀ v : X, Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ≤ Λ * ‖v‖^2)
    (hd : ‖classicalGradient g x‖ ≤ M₁) (v : X) :
    ‖fderiv ℝ (Geometric.principal g) x v‖ ≤ 3*Λ^4*M₁ * ‖v‖ := by
  let H := fderiv ℝ g x v
  have hp := one_pos.trans_le hΛ
  have hw := hg.one.density_pos hx
  obtain ⟨hb,hi⟩ := inverse_norms (hg.symm hx) hΛ hc
  have ht := (trace_bound (g x)⁻¹ H).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [principal_derivative hg hx,neg_mul,neg_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_neg,norm_mul (density g x / 2),Real.norm_of_nonneg hw.le,
    Real.norm_of_nonneg (half_pos hw).le,mul_assoc (3*Λ^4)]
  refine le_trans ?_ ((arithmetic Λ (density g x) ‖H‖ hw.le (norm_nonneg _)
    (density_bound hg hx hΛ hc).2).trans
    (mul_le_mul_of_nonneg_left (metric_direction hd v) (by positivity)))
  exact add_le_add (mul_le_mul_of_nonneg_left (hi H) hw.le)
    (mul_le_mul (mul_le_mul_of_nonneg_left ht (half_pos hw).le) hb (norm_nonneg _)
      (by positivity))

end Recovery
end Curvature.Weighted.Elliptic
