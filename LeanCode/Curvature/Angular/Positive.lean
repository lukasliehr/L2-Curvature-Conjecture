import Curvature.Angular.Mixed
import Curvature.Angular.Positive.Decomposition

/-!
# Removing a nonnegative form

Lemma 80.64 (`st:p1-sphere:positive`). The correction term in the mixed
form is a finite sum of nonnegative real quadratic forms. This gives
the stated upper bound with the full mass of the sphere.
-/

open MeasureTheory

namespace Curvature.Angular

/-- **Lemma 80.64** (`st:p1-sphere:positive`), for every real tangent
square-integrable representative. The empty sum also gives the bound at zero. -/
theorem approxForm_le (N : ℕ) {X : Sphere → Space} (hX : MemLp X 2 σ)
    (ht : Tangent (𝕜 := ℝ) X) :
    approxForm N X ≤ 4 * Real.pi * lpNorm X 2 σ ^ 2 :=
  (approxForm_le_mixedForm N hX ht).trans ((le_abs_self _).trans (mixedForm_bound N hX ht))

end Curvature.Angular
