import Curvature.LowReference.FramedReference.Regularity
import Curvature.Strategy.NormalGraph.Parametrization
import Curvature.Strategy.NormalGraph.PrefixData

/-!
# The development in the normal coordinates of the slab

For `st:fd180-5:normal`. A normalized development depends on its parametrization only through the
product conditions and the initial map, since the initial tensors are those of the leaf map at time
zero. Thus a second parametrization with the same initial leaf map, and equal initial tensors, give
the same development. This is applied to the normal coordinates `(t,x) ↦ X(t,ι₀ x)` of the slab of
a selected product.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.NormalDevelopment

open Harmonic (X)
open Strategy.NormalGraph (SpaceData)
open Temporal (Leaf Parametrization ambient)

local notation "S₃" => 𝓘(ℝ,X)

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] {J : Time.Forward}
    {g : BilinearField I M} {t : M → ℝ} [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)] {g₀ k₀ g₁ k₁ : BilinearField S₃ X}
    {H₀ : SpaceData g₀ k₀} {ι ι' : X → M} {F F' : ℝ × X → M}

/-- A second normal parametrization with the same values at time zero, and equal initial tensors,
define the same normalized maximal development. -/
theorem change (d : Development H₀.datum I J g t ι F) (H₁ : SpaceData g₁ k₁) (hg : g₀ = g₁)
    (hk : k₀ = k₁) (P : Parametrization I g J.toDomain t F') (hF : ∀ x, F' (0,x) = F (0,x))
    (hι : ∀ x, F' (0,x) = ι' x) : Development H₁.datum I J g t ι' F' := by
  have hA : ambient F' 0 = ambient F 0 := funext hF
  refine ⟨d.space,d.vacuum,d.boundary,d.cauchy,d.complete,d.maximal,d.asymptotic,P,hι,?_,?_⟩
  · have h₁ : P.metric 0 = d.product.metric 0 :=
      congrArg (fun f : X → M => inducedField S₃ I f g) hA
    exact (h₁.trans d.initial_metric).trans hg
  · have h₁ : P.second d.space 0 = d.product.second d.space 0 :=
      congrArg (fun f : X → M => Hypersurface.secondForm S₃ I d.space.slab.metric.toSmoothMetric f
        fun x => normal I g t (f x)) hA
    exact (h₁.trans d.initial_second).trans hk

end

end Curvature.LowReference.NormalDevelopment
