import Curvature.Extension.Classical.Final.Dyadic.Exterior
import Curvature.Extension.Classical.Final.Dyadic.Transition

/-!
# Dyadic and transition shell estimates

Items (5) and (6) of `repair:classical-extension:theorem` from the
all-scale annular estimate. The series starts at index three. Its
square sum equals exactly one quarter of the square of the data size.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology Real

namespace Curvature.Extension.Classical.Final

theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

theorem radius_neg_half_sq (j : ℕ) :
    (radius j ^ (-1 / 2 : ℝ)) ^ 2 = (radius j)⁻¹ := by
  rw [← Real.rpow_mul_natCast (radius_pos j).le]
  norm_num [Real.rpow_neg_one]

theorem envelope_sq (δ : ℝ) (j : ℕ) : envelope δ j ^ 2 = δ ^ 2 * (1 / 2 : ℝ) ^ j := by
  rw [envelope, mul_pow, radius_neg_half_sq, radius, one_div, inv_pow]

theorem envelope_sum_sq (δ : ℝ) :
    HasSum (fun j : ℕ ↦ envelope δ (j+3) ^ 2) (δ ^ 2 / 4) := by
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left (δ ^ 2 * (1 / 2 : ℝ) ^ 3)
  convert! hh using 1
  · funext j
    rw [envelope_sq, pow_add]
    ring
  · ring

theorem envelope_sum_sq_bound (δ : ℝ) {Cext : ℝ} (hc : 1 / 4 ≤ Cext) :
    (∑' j : ℕ, envelope δ (j+3) ^ 2) ≤ Cext * δ ^ 2 := by
  rw [(envelope_sum_sq δ).tsum_eq, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hc) (sq_nonneg _)

theorem dyadic_factor (C δ : ℝ) (j : ℕ) :
    C * δ / radius j = C * radius j ^ (-1 / 2 : ℝ) * envelope δ j := by
  rw [div_eq_mul_inv, ← radius_neg_half_sq, envelope]
  ring

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : X → E} {k : X → F} {m : ℕ} {α C δ : ℝ}

theorem AnnulusBound.dyadic (h : AnnulusBound u k m α C δ) (j : ℕ) (hj : 3 ≤ j) :
    holderNorm shellA m α (fun y ↦ u (radius j • y)) +
      holderNorm shellA m α (fun y ↦ radius j • k (radius j • y)) ≤
      ENNReal.ofReal (C * radius j ^ (-1 / 2 : ℝ) * envelope δ j) := by
  rw [← dyadic_factor]
  exact h _ ((by norm_num : (4 : ℝ) ≤ 8).trans (radius_ge_eight hj))

end Curvature.Extension.Classical.Final
