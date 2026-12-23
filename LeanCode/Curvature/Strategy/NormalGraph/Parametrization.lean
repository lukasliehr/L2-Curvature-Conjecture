import Curvature.Geometry.NormalLapse
import Curvature.Geometry.NormalProduct.Dependence.Regular
import Curvature.Geometry.Temporal.Fields

/-!
# Normal products are normal parametrizations

Lemma `st:fe039-1:slab-normal-data`. A smooth normal product has local representatives with an
open domain in time and space, so all its spatial derivatives and their first time derivatives
are continuous up to the faces. Hence it is a normal parametrization for the same clock.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

/-- A smooth normal product is a normal parametrization. -/
theorem parametrization (P : NormalLapse.Product (V := X) I g J t F) :
    Temporal.Parametrization I g J t F where
  embedding := P.embedding
  onto := P.onto
  level := P.level
  smooth _ hs := P.leaf_smooth hs
  immersion _ hs := P.leaf_injective hs
  regular χ hχ a := Temporal.LabelRep.regular fun s hs x hx ha => by
    obtain ⟨R,hR⟩ := P.chart χ hχ s hs x hx a ha
    exact ⟨⟨R.D,R.f,R.isOpen,R.smooth,R.maps,R.agrees⟩,hR⟩
  velocity := P.velocity

end Curvature.Strategy.NormalGraph
