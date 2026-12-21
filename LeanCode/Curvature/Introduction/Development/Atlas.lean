import Curvature.Introduction.Development.Atlas.Restriction
import Curvature.Introduction.Development.Basic

/-!
# Admissible normalized maximal developments

Definition 137.4 (`st:main:admissible`). At every time, including an
attained end, use one relatively open chart window and one weighted
continuous spacetime atlas on that window.
-/

open Filter Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

def Admissible : Prop :=
  ∀ s : J, ∃ U : J.toInterval.Window, s ∈ U.carrier ∧
    ∃ A : d.space.EndAtlas U.carrier, A.WeightedContinuous

/-- A common chart with both full exterior bounds on any given leaf.
The chart can depend on the time. -/
theorem Admissible.leaf {d : Development D I J g t ι F} (hd : d.Admissible) (s : J) :
    ∃ c : EndChart (Leaf J.toDomain t s),
      Weighted.MemWeighted (Weighted.exterior 1) 2 (-1/2)
        (c.metricArray (inducedField S I (Temporal.inclusion J.toDomain t s) g)) ∧
      Weighted.MemWeighted (Weighted.exterior 1) 1 (-3/2) (c.array (d.space.spacelike s).k) := by
  obtain ⟨U,hs,A,hA⟩ := hd s
  exact ⟨A.slice ⟨s,hs⟩,hA.metric ⟨s,hs⟩,hA.second ⟨s,hs⟩⟩

end Curvature.Development
