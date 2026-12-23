import Curvature.Showcase.Leaves.Size
import Curvature.Showcase.Coordinates.Slice

/-!
# The norm of the derivative of the second form in the labels

At every time `s` of a spacetime with the fields `n`, `γ`, `κ` in the labels (`Represents`), the
`L²` norm of `∇κ` that the showcase defines with coordinate formulas in the preferred charts of `S`
is the norm of the covariant derivative of the second form on the leaf at time `s`. By the formula
for `|∇κ|²` in the preferred charts it is the `L²` norm of a tensor on `(S, γ s)`, and the labels
are an isometry with the leaf that carries `κ s` to its second form.
-/

open Set Filter MeasureTheory Manifold IsManifold
open scoped ContDiff ENNReal Topology

noncomputable section

universe u v w z

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    [SecondCountableTopology S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [SecondCountableTopology M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}

theorem Represents.secondForm_eq [MeasurableSpace S] [BorelSpace S] [MeasurableSpace M]
    [BorelSpace M] (R : Represents h P T n γ κ) (s : J) :
    L2 (γ s) (tensorSq (γ s) (κ s) · 1) = h.secondDerivativeSize s :=
  R.secondForm_from s fun hγ hκ x => tensorSq_eq (γ s) hγ (κ s) hκ x 1

end Curvature.Showcase
