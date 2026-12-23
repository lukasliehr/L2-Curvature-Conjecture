import Curvature.Showcase.Statement
import Curvature.Introduction.End
import Curvature.Final.Continuation.SmoothDevelopment

/-!
# The data and developments of the showcase as objects of the library

`InitialData.toMaximal` regards a datum of the showcase as a labelled maximal datum of the library.
`Matches` says that a development of the showcase and a smooth development of the library over the
closed interval `[0,T]` have the same lapse, metrics and second forms in the labels. The parts of
the comparison are stated with these two notions and are independent of each other.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

/-- The conditions of the library on a datum of the showcase. They always hold. -/
structure InitialData.Good (D : InitialData.{u}) : Prop where
  metric : IsRiemannian 𝓘₃ D.g.inner
  complete : metric.LengthComplete
  regular : Atlas.SmoothEntries Initial.basis D.k
  constraints : Initial.Constraints metric D.k

/-- The labelled maximal datum of the library with the same manifold and the same fields. -/
def InitialData.toMaximal (D : InitialData.{u}) (h : D.Good) : MaximalData.{u} where
  M := D.S
  g := D.g.inner
  metric := h.metric
  complete := h.complete
  k := D.k
  regular := h.regular
  symmetric := D.symmetric
  constraints := h.constraints

section Represents

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]

/-- The normal parametrization `P` of the spacetime `h` over the time interval `[0,T]` has the lapse
`n s x`, the metrics `γ s` and the second forms `κ s` in the labels `x ∈ S`. -/
structure Represents (h : Temporal.Space I g J t) (P : Temporal.Parametrization I g J t F) (T : ℝ)
    (n : ℝ → S → ℝ) (γ : ℝ → Metric S) (κ : ℝ → Tensor2 S) : Prop where
  carrier : J.carrier = Icc 0 T
  lapse : ∀ s ∈ Icc 0 T, ∀ x, Curvature.lapse I g t (F (s,x)) = n s x
  metric : ∀ s ∈ Icc 0 T, P.metric s = (γ s).inner
  second : ∀ s ∈ Icc 0 T, P.second h s = κ s

end Represents

/-- The development `E` of the showcase and the smooth development `𝒟` of the library have the same
time interval, and in the labels the same lapse, metrics and second forms. -/
def Matches {D : InitialData.{u}} {h : D.Good} {T : ℝ} (E : Development D T)
    (𝒟 : SmoothDevelopment.{u,v,w,z} (D.toMaximal h)) : Prop :=
  Represents (S := (D.toMaximal h).M) 𝒟.dev.space 𝒟.dev.product T E.n E.g E.k

end Curvature.Showcase
