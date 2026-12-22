import Curvature.Optical.Estimates.Cutoff

/-!
# A scaled Euclidean cutoff

Part 14, `st:xb-145:scaled-cutoff`. The radial profile and its dilation formula come
from the verified dilated cutoff in dimension three. The function is locally constant
on the open sets `|z| < m` and `|z| > 2m`, so its derivative vanishes there.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Curvature.Optical.Section

/-- A dilation of a function that is one on the closed unit ball and zero outside the open
ball of radius two has zero derivative inside radius `m` and outside radius `2m`. -/
theorem fderiv_dilate_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {χ : V → ℝ}
    (h₁ : ∀ x, ‖x‖ ≤ 1 → χ x = 1) (h₀ : ∀ x, 2 ≤ ‖x‖ → χ x = 0) {m : ℝ} (hm : 0 < m) {z : V}
    (hz : ‖z‖ < m ∨ 2 * m < ‖z‖) : fderiv ℝ (fun y => χ (m⁻¹ • y)) z = 0 := by
  have hn (y : V) : ‖m⁻¹ • y‖ = ‖y‖ / m := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), div_eq_inv_mul]
  obtain hz | hz := hz
  · have he : (fun y => χ (m⁻¹ • y)) =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      exact h₁ _ ((hn y).trans_le ((div_le_one hm).mpr (le_of_lt hy)))
    rw [he.fderiv_eq, fderiv_const_apply]
  · have he : (fun y => χ (m⁻¹ • y)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
      exact h₀ _ (((le_div_iff₀ hm).mpr (le_of_lt hy)).trans_eq (hn y).symm)
    rw [he.fderiv_eq, fderiv_const_apply]

/-- One smooth profile and one derivative bound `M` serve every scale `m > 0`. Here
`m⁻¹ • z` is `z / m`, and the norm of `fderiv` is the operator norm. -/
theorem scaled_cutoff : ∃ (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (M : ℝ), 0 ≤ M ∧ ContDiff ℝ ∞ χ ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, ‖x‖ ≤ 1 → χ x = 1) ∧ (∀ x, 2 ≤ ‖x‖ → χ x = 0) ∧
    (∀ x, ‖fderiv ℝ χ x‖ ≤ M) ∧ ∀ m : ℝ, 0 < m →
      ContDiff ℝ ∞ (fun y => χ (m⁻¹ • y)) ∧ HasCompactSupport (fun y => χ (m⁻¹ • y)) ∧
      ∀ z, fderiv ℝ (fun y => χ (m⁻¹ • y)) z = m⁻¹ • fderiv ℝ χ (m⁻¹ • z) ∧
        ‖fderiv ℝ (fun y => χ (m⁻¹ • y)) z‖ ≤ M / m ∧
        (‖z‖ < m ∨ 2 * m < ‖z‖ → fderiv ℝ (fun y => χ (m⁻¹ • y)) z = 0) := by
  obtain ⟨χ, hc, hk, -, hx, -, -, hb, hs⟩ := dilated_cutoff 3
  refine ⟨χ, ⨆ y, ‖fderiv ℝ χ y‖, Real.iSup_nonneg fun _ => norm_nonneg _, hc,
    fun x => (hx x).1, fun x => (hx x).2.1, fun x => (hx x).2.2, le_ciSup hb, fun m hm => ?_⟩
  refine ⟨hc.comp (contDiff_id.const_smul m⁻¹),
    hk.comp_homeomorph (Homeomorph.smulOfNeZero m⁻¹ (inv_ne_zero hm.ne')), fun z =>
      ⟨(hs m hm).1 z, ?_, fderiv_dilate_eq_zero (fun x => (hx x).2.1) (fun x => (hx x).2.2) hm⟩⟩
  exact (fderiv_dilate_le (hc.differentiable (by simp)) hb hm z).trans_eq
    (by rw [div_eq_inv_mul])

end Curvature.Optical.Section
