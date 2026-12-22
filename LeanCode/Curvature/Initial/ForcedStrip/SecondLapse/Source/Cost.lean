import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Finiteness

/-!
# Constant for the second variation source

Lemma 49.25 (`st:initial-angular:second-A`). The angular comparison
size majorizes one. This permits the first-variation square and
products of two small factors to be estimated with the same linear
right side as the other terms.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse

namespace Source

def coefficient (l c : ℝ≥0∞) :=
  4 * (6 * (8 * (l^2 * c))^2) + l * (6 * (l * 2)) +
    2 * (8 * (2 * ((c^2+1) * (l + l*l)) + 2 * (c * (l*c)) + l*l)) +
    4 * (2 * ((c^2+1)*l))

theorem coefficient_finite (l c : ℝ) :
    coefficient (ENNReal.ofReal l) (ENNReal.ofReal c) < ⊤ := by
  unfold coefficient
  finiteness

theorem collect (l c δ m : ℝ≥0∞) (he : δ ≤ 1) (hm : 1 ≤ m) :
    let A := l*δ
    let B := (c^2+1)*m
    let D := c*δ
    4 * (6 * (8 * (l^2 * D))^2) + l * (6 * (A * (2 * m))) +
      2 * (8 * (2 * (B * (A + A*A)) + 2 * (c * (A * D)) + A * (l*m))) +
      4 * (2 * (B * A)) ≤ coefficient l c * δ * m := by
  intro A B D
  have hc : δ^2 ≤ δ := pow_le_of_le_one zero_le he (by decide : (2:ℕ) ≠ 0)
  have hc' : δ^2 ≤ δ*m := hc.trans (le_mul_of_one_le_right zero_le hm)
  have h₁ : 4 * (6 * (8 * (l^2 * D))^2) ≤ 4 * (6 * (8 * (l^2 * c))^2) * (δ*m) := by
    refine le_trans ?_ (mul_le_mul_right hc' _)
    exact le_of_eq (by unfold D; ring)
  have h₂ : A + A*A ≤ (l+l*l)*δ := by
    rw [add_mul]
    exact add_le_add le_rfl ((le_of_eq (show A*A = l*l*δ^2 by unfold A; ring)).trans
      (mul_le_mul_right hc _))
  have h₃ : c * (A * D) ≤ c*(l*c)*(δ*m) := by
    refine le_trans ?_ (mul_le_mul_right hc' _)
    exact le_of_eq (by unfold A D; ring)
  calc
    _ ≤ 4 * (6 * (8 * (l^2 * c))^2) * (δ*m) + l * (6 * (A * (2 * m))) +
        2 * (8 * (2 * (B * ((l + l*l)*δ)) + 2 * (c*(l*c)*(δ*m)) + A * (l*m))) +
        4 * (2 * (B * A)) := by gcongr
    _ = _ := by unfold coefficient A B; ring

end Source

def sourceCost (CL C₁ : ℝ) :=
  CL + (Source.coefficient (ENNReal.ofReal CL) (ENNReal.ofReal C₁)).toReal

theorem sourceCost_pos {CL : ℝ} (hc : 1 ≤ CL) (C₁ : ℝ) : 0 < sourceCost CL C₁ :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hc) ENNReal.toReal_nonneg

end Curvature.Initial.ForcedStrip.SecondLapse
