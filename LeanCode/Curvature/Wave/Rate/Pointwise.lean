import Curvature.Wave.WeightedDefs
import Curvature.Wave.System.Cone
import Curvature.Wave.System.Speed

/-!
# Weighted source estimate on a shrinking ball

Proposition 18.8(1) (`sc:wave:finite-propagation`). The speed inequality
allows us to discard the term containing the cutoff derivative. For the
source pairing we use `w² ≤ w` before taking the square root, so a single
weighted energy remains. Neither the energy nor the cutoff is divided out.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Wave.System

variable {d q : ℕ} {S : System d q} {T R v lam Λ C t : ℝ} {x₀ : Eucl d}
    {U F : Point d → Eucl q} {w g : Point d → ℝ} {p : Point d}

/-- Coercivity controls the unweighted length even at a zero of the field. -/
theorem CoerciveAt.length_sq (hc : S.CoerciveAt lam Λ p) (hl : 0 < lam)
    (U : Point d → Eucl q) : ‖U p‖ ^ 2 ≤ 2 / lam * S.energy U p := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith only [(hc.energy_bounds U).1]

theorem CoerciveAt.weighted_length (hc : S.CoerciveAt lam Λ p) (hl : 0 < lam)
    (U : Point d → Eucl q) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    a * ‖U p‖ ≤ Real.sqrt (2 / lam) * Real.sqrt (a * S.energy U p) := by
  have he : (a * ‖U p‖) ^ 2 ≤ 2 / lam * (a * S.energy U p) := by
    rw [mul_pow, mul_left_comm (2 / lam)]
    exact mul_le_mul (by rw [sq]; exact mul_le_of_le_one_left ha.1 ha.2) (hc.length_sq hl U) (sq_nonneg _) ha.1
  have h := Real.sqrt_le_sqrt he
  rwa [Real.sqrt_sq (mul_nonneg ha.1 (norm_nonneg _)),
    Real.sqrt_mul (by positivity : 0 ≤ 2 / lam)] at h

theorem CoerciveAt.weighted_pairing (hc : S.CoerciveAt lam Λ p) (hl : 0 < lam)
    (U F : Point d → Eucl q) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    a * ⟪U p, F p⟫ ≤ Real.sqrt (2 / lam) * (‖F p‖ * Real.sqrt (a * S.energy U p)) := by
  calc
    _ ≤ a * (‖U p‖ * ‖F p‖) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm ..)) ha.1
    _ = a * ‖U p‖ * ‖F p‖ := (mul_assoc ..).symm
    _ ≤ Real.sqrt (2 / lam) * Real.sqrt (a * S.energy U p) * ‖F p‖ :=
      mul_le_mul_of_nonneg_right (hc.weighted_length hl U ha) (norm_nonneg _)
    _ = _ := by ring

theorem CoerciveAt.correction_bound (hc : S.CoerciveAt lam Λ p) (hl : 0 < lam)
    (U : Point d → Eucl q) (hC : 0 ≤ C) (hbound : ‖S.correction T p‖ ≤ C) :
    ⟪U p, S.correction T p (U p)⟫ ≤ 2 * (lam⁻¹ * C) * S.energy U p := by
  calc
    _ ≤ ‖S.correction T p‖ * ‖U p‖ ^ 2 :=
      (le_abs_self _).trans (quadratic_bound _ _)
    _ ≤ C * (2 / lam * S.energy U p) :=
      mul_le_mul hbound (hc.length_sq hl U) (sq_nonneg _) hC
    _ = _ := by ring

theorem weightedSource_le (hc : S.CoerciveAt lam Λ p) (hl : 0 < lam) (hs : S.SpeedAt v p)
    (hy : ‖p.2 - x₀‖ ≤ R - v * p.1) (hC : 0 ≤ C) (hbound : ‖S.correction T p‖ ≤ C)
    (hw : w p ∈ Icc (0 : ℝ) 1) (hg : 0 ≤ g p) :
    S.weightedSource T R v x₀ U F w g p ≤
      2 * (lam⁻¹ * C) * (w p * S.energy U p) +
      Real.sqrt (2 / lam) * (‖F p‖ * Real.sqrt (w p * S.energy U p)) := by
  have hflux := positive_speed_flux U hs (hc.nonneg hl) ((norm_nonneg _).trans hy) hy
  unfold weightedSource
  refine (sub_le_self _ (mul_nonneg hg hflux)).trans ?_
  rw [mul_add, add_comm, mul_left_comm (2 * _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc.correction_bound hl U hC hbound) hw.1)
    (hc.weighted_pairing hl U F hw)

theorem weighted_energy_density_nonneg (ht : t ∈ Icc 0 T) (hl : 0 < lam)
    (hco : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hw : ∀ x, 0 ≤ w (t, x)) (hw0 : ∀ x, R - v * t ≤ ‖x - x₀‖ → w (t, x) = 0)
    (x : Eucl d) : 0 ≤ w (t, x) * S.energy U (t, x) := by
  rcases le_total ‖x - x₀‖ (R - v * t) with hx | hx
  · exact mul_nonneg (hw x) ((hco (t, x) ⟨ht, hx⟩).energy_nonneg hl U)
  · rw [hw0 x hx, zero_mul]

theorem weightedEnergy_nonneg (ht : t ∈ Icc 0 T) (hl : 0 < lam)
    (hco : ∀ p ∈ closedCone T R v x₀, S.CoerciveAt lam Λ p)
    (hw : ∀ x, 0 ≤ w (t, x)) (hw0 : ∀ x, R - v * t ≤ ‖x - x₀‖ → w (t, x) = 0) :
    0 ≤ S.weightedEnergy U w t :=
  integral_nonneg (weighted_energy_density_nonneg ht hl hco hw hw0)

end Curvature.Wave.System
