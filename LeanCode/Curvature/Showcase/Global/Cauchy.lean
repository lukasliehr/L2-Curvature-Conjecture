import Curvature.Showcase.Causal.Cauchy
import Curvature.Showcase.Global.Limits

/-!
# The Cauchy property as limits of causal curves

The levels of the clock are Cauchy hypersurfaces if and only if every causal curve of labels over an
interval in `[0,T]` has limits at both ends.
-/

open Set Filter Manifold
open scoped ContDiff Topology
noncomputable section

set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}

/-- **The Cauchy property in the labels.** The proof uses neither `0 < T` nor the description of the
boundary, which are part of the given data. -/
theorem Represents.cauchy_iff (R : Represents h P T n γ κ) (_hT : 0 < T)
    (_hb : I.boundary M = t ⁻¹' {0} ∪ t ⁻¹' {T}) :
    (∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s) ↔
      ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → ∀ x, CausalOn n γ x (Ioo a b) →
        (∃ p, Tendsto x (𝓝[>] a) (𝓝 p)) ∧ ∃ p, Tendsto x (𝓝[<] b) (𝓝 p) :=
  ⟨R.limits_of_cauchy,R.cauchy_of_limits⟩

end Curvature.Showcase
