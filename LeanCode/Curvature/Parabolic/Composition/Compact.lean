import Curvature.Parabolic.Composition.Compact.Difference

/-!
# Compact approximants for smooth substitution at order four

Compact-support estimates of `sc:parabolic:composition` for one scalar
output component. The constants are independent of the exterior disk,
the jet ball, the Sobolev radius and the function. The value estimate
uses derivatives through order four and the difference estimate uses
one additional derivative.
-/

open scoped ContDiff SchwartzMap
noncomputable section

namespace Curvature.Parabolic.Composition.Compact
open Sobolev.Product (size)

def C := factor 4

theorem one_le_C : 1 ≤ C := one_le_factor 4

variable {G : X × Z → ℝ} {y₀ y₁ : X} {r ρ A R : ℝ} {q p : 𝓢(X,Z)}

theorem bound (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (hr : 0 < r) (he₁ : r < ‖y₁-y₀‖) (hρ : 0 < ρ) (hA : 0 ≤ A) (hR : 0 < R)
    (h : Bound G 4 ρ A)
    (hq : HasCompactSupport q) (hqρ : ∀ y, ‖q y‖ ≤ ρ) (hqR : size 4 q ≤ R) :
    size 4 (apply G q hG he hq) ≤ C * A * (1+r) * (1+R)^4 :=
  value 4 le_rfl hG he hr he₁ hρ hA hR h hq hqρ hqR

theorem difference (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (hr : 0 < r) (he₁ : r < ‖y₁-y₀‖) (hρ : 0 < ρ) (hA : 0 ≤ A) (hR : 0 < R)
    (h : Bound G 5 ρ A)
    (hq : HasCompactSupport q) (hqρ : ∀ y, ‖q y‖ ≤ ρ) (hqR : size 4 q ≤ R)
    (hp : HasCompactSupport p) (hpρ : ∀ y, ‖p y‖ ≤ ρ) (hpR : size 4 p ≤ R) :
    size 4 (apply G q hG he hq - apply G p hG he hp) ≤
      C * A * (1+r) * (1+R)^4 * size 4 (q-p) :=
  change_bound 4 le_rfl hG he hr he₁ hρ hA hR h hq hqρ hqR hp hpρ hpR

end Curvature.Parabolic.Composition.Compact
