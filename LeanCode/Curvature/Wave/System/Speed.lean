import Curvature.Wave.System.Basic

/-!
# Speed and the boundary term of a shrinking cone

Definition 18.5 (`st:wave:system-setting`) and Proposition 18.8(4)
(`sc:wave:finite-propagation`). All operator norms are the induced norms
for real Euclidean vectors.
-/

open Metric Set
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {p : Point d} {lam Λ v r : ℝ} {y : Eucl d}

theorem System.CoerciveAt.nonneg (hc : S.CoerciveAt lam Λ p) (hl : 0 < lam) (ξ : Eucl q) :
    0 ≤ ⟪ξ, S.A₀ p ξ⟫ :=
  (mul_nonneg hl.le (sq_nonneg _)).trans (hc ξ).1

theorem System.CoerciveAt.energy_nonneg (hc : S.CoerciveAt lam Λ p) (hl : 0 < lam)
    (U : Point d → Eucl q) : 0 ≤ S.energy U p :=
  mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hc.nonneg hl _)

theorem System.CoerciveAt.energy_bounds (hc : S.CoerciveAt lam Λ p) (U : Point d → Eucl q) :
    lam / 2 * ‖U p‖ ^ 2 ≤ S.energy U p ∧ S.energy U p ≤ Λ / 2 * ‖U p‖ ^ 2 := by
  unfold energy
  constructor <;> linarith only [(hc (U p)).1, (hc (U p)).2]

theorem quadratic_bound (M : Operator q) (ξ : Eucl q) :
    |⟪ξ, M ξ⟫| ≤ ‖M‖ * ‖ξ‖ ^ 2 := by
  calc
    _ ≤ ‖ξ‖ * ‖M ξ‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (‖M‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (M.le_opNorm ξ) (norm_nonneg _)
    _ = _ := by ring

/-- Proposition 18.8(4), a sufficient speed criterion. -/
theorem speed_of_operator_bound (hc : S.CoerciveAt lam Λ p) (hv : 0 ≤ v)
    (h : ∑ j, ‖S.A j p‖ ≤ lam * v) : S.SpeedAt v p := by
  refine ⟨hv, fun ω hω ξ => ?_⟩
  calc
    _ ≤ ∑ j, |ω j * ⟪ξ, S.A j p ξ⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖S.A j p‖ * ‖ξ‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hw : |ω j| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le ω j).trans hω.le
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (quadratic_bound _ _)
    _ = (∑ j, ‖S.A j p‖) * ‖ξ‖ ^ 2 := (Finset.sum_mul ..).symm
    _ ≤ lam * v * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = v * (lam * ‖ξ‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc ξ).1 hv

/-- Homogeneous form of the directional speed bound. -/
theorem System.SpeedAt.bound (hs : S.SpeedAt v p)
    (y : Eucl d) (ξ : Eucl q) :
    |∑ j, y j * ⟪ξ, S.A j p ξ⟫| ≤ v * ‖y‖ * ⟪ξ, S.A₀ p ξ⟫ := by
  by_cases hy : y = 0
  · simp [hy]
  have hp := norm_pos_iff.mpr hy
  let ω := ‖y‖⁻¹ • y
  have hω : ‖ω‖ = 1 := by
    rw [show ω = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have he : (∑ j, y j * ⟪ξ, S.A j p ξ⟫) = ‖y‖ * ∑ j, ω j * ⟪ξ, S.A j p ξ⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ω, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  rw [he, abs_mul, abs_of_pos hp, mul_comm v, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs.2 ω hω ξ) hp.le

/-- The factor multiplying the nonnegative cutoff derivative in the cone calculation. -/
theorem positive_speed_flux (U : Point d → Eucl q) (hs : S.SpeedAt v p)
    (hA : ∀ ξ, 0 ≤ ⟪ξ, S.A₀ p ξ⟫) (hr : 0 ≤ r) (hy : ‖y‖ ≤ r) :
    0 ≤ v * r * S.energy U p + ∑ j, y j * S.flux U j p := by
  by_cases hz : y = 0
  · have he : 0 ≤ S.energy U p := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hA _)
    simpa [hz] using mul_nonneg (mul_nonneg hs.1 hr) he
  have h := (hs.bound y (U p)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hs.1) (hA _))
  simp only [System.energy, System.flux, mul_left_comm (y _) (1 / 2 : ℝ), ← Finset.mul_sum]
  linarith only [(abs_le.mp h).1]

end Curvature.Wave
