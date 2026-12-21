import Curvature.Introduction.Development.AtlasCut.Chart

/-!
# An end chart on the initial labels

For `st:fd217-1:leaf`, the full leaf at zero has one chart for the
metric and the second form. Pull that single chart back along the
initial identification. Its two Cartesian representatives agree on
the entire open exterior, hence also for the restricted measure.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature.Development.Admissible

open Harmonic (X)
open Temporal (Leaf)
open Weighted (exterior vol)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    {d : Development D I J g t ι F}

/-- The slice identification and its two pullback equations already
hold for a C¹ clock. -/
theorem initial_end (hd : d.Admissible) : D.AsymptoticallyFlat := by
  obtain ⟨c,hg,hk⟩ := hd.leaf ⟨0,J.zero⟩
  have he : ∀ᵐ x ∂vol (exterior 1), x ∈ exterior 1 :=
    ae_restrict_mem (exterior 1).isOpen.measurableSet
  refine ⟨c.pull d.initialMap, (D.decays_congr _ ?_ ?_).mpr ⟨hg,hk⟩⟩
  · exact he.mono fun _ hx => c.pull_metricArray d.initialMap d.initial_pullback.1 hx
  · exact he.mono fun _ hx => c.pull_array d.initialMap d.initial_pullback.2 hx

end Curvature.Development.Admissible
