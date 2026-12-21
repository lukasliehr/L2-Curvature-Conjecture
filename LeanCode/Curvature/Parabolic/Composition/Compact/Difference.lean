import Curvature.Parabolic.Composition.Compact.Value

/-!
# Differences of compact substitutions

Subtract the two chain rules. A difference of coefficients is
estimated inductively and multiplies the first differentiated jet.
An unchanged coefficient uses the value estimate and multiplies
a differentiated difference. Only the former needs the extra order.
-/

open Set Filter MeasureTheory
open scoped ENNReal Real InnerProductSpace SchwartzMap LineDeriv
noncomputable section

namespace Curvature.Parabolic.Composition.Compact

open Sobolev (Domain axis)
open Sobolev.Product (size size_nonneg size_mono size_zero size_succ_sq jet dot c c_nonneg)
open Metric
open scoped ContDiff

variable {G : X × Z → ℝ} {y₀ y₁ : X} {r ρ A R : ℝ} {k : ℕ} {q p : 𝓢(X,Z)}

theorem derivative_difference (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (he₁ : r < ‖y₁-y₀‖) (hq : HasCompactSupport q) (hp : HasCompactSupport p) (i : Fin 2) :
    jet (apply G q hG he hq - apply G p hG he hp) (some i) =
      (coeff hG he he₁ hq (.inl i) - coeff hG he he₁ hp (.inl i)) +
        ∑ a, (slot hG he he₁ hq i a - slot hG he he₁ hp i a) := by
  rw [jet_sub,derivative hG he he₁ hq,derivative hG he he₁ hp,Finset.sum_sub_distrib]
  unfold slot coeff
  abel

theorem change_bound (k : ℕ) (hk : k ≤ 4) (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (hr : 0 < r) (he₁ : r < ‖y₁-y₀‖) (hρ : 0 < ρ) (hA : 0 ≤ A) (hR : 0 < R)
    (h : Bound G (k+1) ρ A)
    (hq : HasCompactSupport q) (hqρ : ∀ y, ‖q y‖ ≤ ρ) (hqR : size 4 q ≤ R)
    (hp : HasCompactSupport p) (hpρ : ∀ y, ‖p y‖ ≤ ρ) (hpR : size 4 p ≤ R) :
    size k (apply G q hG he hq - apply G p hG he hp) ≤ budget k A r R * size 4 (q-p) := by
  induction k generalizing G with
  | zero =>
    exact (zero_difference hG he hA h hq hqρ hp hpρ).trans
      (mul_le_mul_of_nonneg_right (base_budget hr hA R).2 (size_nonneg _ _))
  | succ k ih =>
    have h' : Bound G (k+1) ρ A := h.mono (by omega)
    have hh := mul_le_mul_of_nonneg_right (enlarge (hA.trans (le_budget k hA hr hR)) hR)
      (size_nonneg 4 (q-p))
    have hc (i : Slot) :
        size k (coeff hG he he₁ hq i - coeff hG he he₁ hp i) ≤ budget k A r R * size 4 (q-p) :=
      ih (by omega) (der_smooth hG i) (he.deriv hG he₁ i) (h.deriv i)
    rw [budget_succ,mul_assoc (30 * B)]
    refine step _ (fun i => coeff hG he he₁ hq (.inl i) - coeff hG he he₁ hp (.inl i))
      (fun i a => slot hG he he₁ hq i a - slot hG he he₁ hp i a)
      (derivative_difference hG he he₁ hq hp)
      ((ih (by omega) hG he h').trans hh) (fun i => (hc (.inl i)).trans hh) ?_
    intro i a
    refine slot_difference (by omega) hG he hr he₁ hρ hA hR h' hq hqR hp i a (hc _) ?_
    exact (value k (by omega) (der_smooth hG _) (he.deriv hG he₁ _) hr he₁ hρ hA hR
      ((h.deriv _).mono (by omega)) hp hpρ hpR).trans (valueCost_le k hr hA hR)

end Curvature.Parabolic.Composition.Compact
