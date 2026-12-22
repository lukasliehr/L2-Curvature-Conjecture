import Curvature.Exterior.Interior.Cutoff.Norms

/-!
# Absorbing the leading coefficient error

For `st:fd094-1:schauder-step` the prescribed threshold absorbs a
quarter of the weighted Hessian norm. All remaining coefficients
depend only on the exponent, the two radii and the drift bound.
-/

open MeasureTheory
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Interior

open Elliptic
open Einstein (Mat)
open Cutoff (firstCost secondCost)

variable {r s p H : ℝ}

theorem Cutoff.threshold (hp : p = 6 ∨ p = 12) :
    CZ.C p * CZ.Localization.ε p (1/2) 2 = 1/4 := by
  have hn : p ≠ 2 := by rcases hp with rfl|rfl <;> norm_num
  have h := CZ.Localization.ε_eq (by norm_num : (0:ℝ) < 1/2) p 2
  rw [CZ.Localization.constant,CZ.Localization.Cp,if_neg hn] at h
  linarith only [h]

private theorem absorb {c ε a b x y j u : ℝ}
    (hc : 0 < c) (hε : c * ε = 1/4) (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hj : 0 ≤ j) (hu : 0 ≤ u)
    (he : x ≤ c * (j + ε * x + H * y) + (1 + √3 * c) * (a * y + b * u)) :
    x ≤ 2 * (c * (1 + H) + (1 + √3 * c) * (a + b)) * (j + u + y) := by
  have hy' : y ≤ j + u + y := by linarith
  have hj' : j ≤ j + u + y := by linarith
  have hu' : u ≤ j + u + y := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add hj' (mul_le_mul_of_nonneg_left hy' hH)) hc.le
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hy' ha)
    (mul_le_mul_of_nonneg_left hu' hb)) (by positivity : 0 ≤ 1 + √3 * c)
  have h₃ : c * ε * x = 1/4 * x := by rw [hε]
  linarith only [hx,he,h₁,h₂,h₃]

theorem cutoff_bound (hr : 0 < r) (hrs : r < s) (hp : p = 6 ∨ p = 12) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Space → Mat 3) (B : Space → Space) (u : Space → ℝ),
      ContDiffOn ℝ ∞ u (O s) →
      (∀ x ∈ O s, ‖A x - 1‖ ≤ CZ.Localization.ε p (1/2) 2) →
      (∀ x ∈ O s, ‖B x‖ ≤ H) →
      MemLp u (ENNReal.ofReal p) (μ s) → MemLp (J A B u) (ENNReal.ofReal p) (μ s) →
      X r s p u ≤ C * (W s p A B u + Y r s p u) := by
  have hp' : 1 < p := by rcases hp with rfl|rfl <;> norm_num
  have hε := CZ.Localization.ε_pos (by norm_num : (0:ℝ) < 1/2) p 2
  have hc := zero_lt_one.trans_le (CZ.one_le_C p)
  obtain ⟨ha,hb⟩ := Cutoff.costs hrs
  refine ⟨2 * (CZ.C p * (1 + H) + (1 + √3 * CZ.C p) * (firstCost r s + secondCost r s)),
    by positivity,fun A B u hu hA hB hm hj => ?_⟩
  exact absorb hc (Cutoff.threshold hp) ha hb hH ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (Cutoff.estimate hr hrs hp' hε.le hH hu hA hB hm hj)

end Curvature.Exterior.Interior
