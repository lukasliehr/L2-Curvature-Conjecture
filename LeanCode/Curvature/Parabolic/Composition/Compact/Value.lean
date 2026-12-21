import Curvature.Parabolic.Composition.Compact.Products
import Curvature.Parabolic.Composition.Compact.Zero

/-!
# Compact substitution through order four

The only exceptional step is from zero to one. The pure spatial
derivatives vanish on the exterior, and the factor multiplying the
first derivative of the jet is bounded pointwise. Thus this step
needs only one coefficient derivative and one power of the radius.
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

def valueCost (k : ℕ) (A r R : ℝ) :=
  if k = 0 then budget k A r R * (1+R) else budget k A r R

theorem valueCost_le (k : ℕ) (hr : 0 < r) (hA : 0 ≤ A) (hR : 0 < R) :
    valueCost k A r R ≤ budget k A r R * (1+R) := by
  unfold valueCost
  split
  · exact le_rfl
  · exact enlarge (hA.trans (le_budget k hA hr hR)) hR

theorem spatial_zero (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (hr : 0 < r) (he₁ : r < ‖y₁-y₀‖) (hρ : 0 < ρ) (hA : 0 ≤ A) (hR : 0 < R)
    (h : Bound G 1 ρ A) (hq : HasCompactSupport q) (hqρ : ∀ y, ‖q y‖ ≤ ρ) (i : Fin 2) :
    size 0 (coeff hG he he₁ hq (.inl i)) ≤ budget 0 A r R * (1+R) := by
  have hd := he.deriv hG he₁ (.inl i)
  refine (on_disk (der_smooth hG _) hd hr hρ hA (h.deriv _) hq hqρ ?_).trans
    ((base_budget hr hA R).1.trans (enlarge (hA.trans (le_budget 0 hA hr hR)) hR))
  intro y hy
  rw [hd y hy,he.zero hG he₁ i,he.zero hG he₁ i]

theorem value (k : ℕ) (hk : k ≤ 4) (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (hr : 0 < r) (he₁ : r < ‖y₁-y₀‖) (hρ : 0 < ρ) (hA : 0 ≤ A) (hR : 0 < R)
    (h : Bound G (max k 1) ρ A)
    (hq : HasCompactSupport q) (hqρ : ∀ y, ‖q y‖ ≤ ρ) (hqR : size 4 q ≤ R) :
    size k (apply G q hG he hq) ≤ valueCost k A r R := by
  induction k generalizing G with
  | zero => exact zero_bound hG he hr hρ hA h hq hqρ hqR
  | succ k ih =>
    have h' : Bound G (k+1) ρ A := h.mono (le_max_left _ _)
    have hl : size k (apply G q hG he hq) ≤ valueCost k A r R :=
      ih (by omega) hG he (h'.mono (by omega))
    have hc (i : Slot) (hi : 1 ≤ k) :
        size k (coeff hG he he₁ hq i) ≤ budget k A r R := by
      have hh := ih (by omega) (der_smooth hG i) (he.deriv hG he₁ i)
        ((h'.deriv i).mono (by omega))
      rwa [valueCost,if_neg (by omega : k ≠ 0)] at hh
    rw [valueCost,if_neg (by omega : k+1 ≠ 0),budget_succ]
    refine step _ (fun i => coeff hG he he₁ hq (.inl i)) (slot hG he he₁ hq)
      (derivative hG he he₁ hq) (hl.trans (valueCost_le k hr hA hR)) ?_
      (fun i a => slot_bound (by omega) hG he hr he₁ hρ hA hR h' hq hqρ hqR i a (hc _))
    intro i
    by_cases hi : 1 ≤ k
    · exact (hc _ hi).trans (enlarge (hA.trans (le_budget k hA hr hR)) hR)
    have hz : k = 0 := by omega
    subst k
    exact spatial_zero hG he hr he₁ hρ hA hR h' hq hqρ i

end Curvature.Parabolic.Composition.Compact
