import Curvature.Parabolic.Composition.Array.Param
import Curvature.Parabolic.Composition.Smooth

/-!
# Smooth substitution with finite-dimensional array output

Lemma `sc:parabolic:composition`. Smoothness follows by simultaneous
assembly of the projected scalar substitutions. The estimates and the
pointwise representative are `VectorParam.estimate`,
`VectorParam.difference` and `VectorParam.value_apply`.
-/

open Set
open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Composition

variable {ι : Type*} [Fintype ι] {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {G : D → X × Z → EuclideanSpace ℝ ι} {P : Set D}
    {y₀ y₁ : X} {r : ℝ}

theorem VectorParam.contDiff (h : VectorParam G P y₀ y₁ r) :
    ContDiffOn ℝ ∞ h.value (P ×ˢ univ) :=
  h.contDiff_of toEuclidean fun i => (h.coordinate toEuclidean i).contDiff

end Curvature.Parabolic.Composition
