import Curvature.Weighted.Products.Gradient

/-!
# Radial profiles constant near the centre

Both exterior cutoffs in the Einstein estimates use the same radial
composition rule. The derivative estimate is in the Hilbert operator
norm of the differential on the full Euclidean space.

See `st:einstein-b:weights`.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Weights
open Sobolev (Domain)

def radial (f : ℝ → ℝ) (L : ℝ) (x : Domain 3) : ℝ := f (‖x‖ / L)

variable {f : ℝ → ℝ} {k : ℕ∞ω} {L C : ℝ} {x : Domain 3}

theorem radial_zero (hf : ∀ s ≤ 1, f s = 0) (hL : 0 < L) (hx : ‖x‖ ≤ L) :
    radial f L x = 0 := hf _ ((div_le_one hL).mpr hx)

theorem radial_one (hf : ∀ s ≥ 2, f s = 1) (hL : 0 < L) (hx : 2*L ≤ ‖x‖) :
    radial f L x = 1 := hf _ ((le_div_iff₀ hL).mpr hx)

theorem radial_regular (hf : ContDiff ℝ k f) (hz : ∀ s ≤ 1, f s = 0) (hL : 0 < L) :
    ContDiff ℝ k (radial f L) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : Domain 3) hL] with y hy
    exact radial_zero hz hL (by simpa [mem_closedBall] using (ball_subset_closedBall hy))
  exact hf.contDiffAt.comp x ((contDiffAt_id.norm ℝ hx).div_const L)

theorem radial_fderiv (hf : Differentiable ℝ f) (L : ℝ) (hx : x ≠ 0) :
    fderiv ℝ (radial f L) x =
      (deriv f (‖x‖ / L) / (L * ‖x‖)) • innerSL ℝ x := by
  have hn := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).sqrt
    (by simpa using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx) |>.ne')
  have hd : HasFDerivAt (fun y : Domain 3 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have he : ‖x‖⁻¹ • innerSL ℝ x = (1/(2*‖x‖)) •
        (2 • innerSL ℝ x).comp (ContinuousLinearMap.id ℝ (Domain 3)) := by
      ext v
      simp only [smul_apply,smul_eq_mul,two_smul,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply,add_apply]
      ring
    rw [he]
    simpa only [id_eq,Real.sqrt_sq (norm_nonneg _)] using! hn
  have hr : HasFDerivAt (fun y : Domain 3 => ‖y‖ / L)
      (L⁻¹ • ‖x‖⁻¹ • innerSL ℝ x) x := by
    simpa only [Pi.smul_def,smul_eq_mul,div_eq_inv_mul] using! hd.const_smul L⁻¹
  have he := ((hf (‖x‖ / L)).hasDerivAt.comp_hasFDerivAt x hr).fderiv
  rw [show radial f L = f ∘ (fun y : Domain 3 => ‖y‖ / L) from rfl,he,smul_smul,smul_smul]
  congr 1
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem radial_deriv (hf : Differentiable ℝ f) (hz : ∀ s ≤ 1, f s = 0)
    (hb : ∀ s, |deriv f s| ≤ C) (hL : 0 < L) (x : Domain 3) :
    ‖fderiv ℝ (radial f L) x‖ ≤ C / L := by
  by_cases hx : x = 0
  · subst x
    have he : radial f L =ᶠ[𝓝 (0 : Domain 3)] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0 : Domain 3) hL] with y hy
      exact radial_zero hz hL (by simpa [mem_closedBall] using (ball_subset_closedBall hy))
    rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
    exact div_nonneg ((abs_nonneg _).trans (hb 0)) hL.le
  rw [radial_fderiv hf L hx,norm_smul,innerSL_apply_norm,Real.norm_eq_abs,abs_div,
    abs_of_pos (mul_pos hL (norm_pos_iff.mpr hx)),← div_div,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
  exact div_le_div_of_nonneg_right (hb _) hL.le

end Curvature.Einstein.Weights
