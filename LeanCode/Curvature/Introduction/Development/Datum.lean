import Curvature.Introduction.Development.Datum.Constraints
import Curvature.Introduction.Development.EndCurvature

/-!
# Maximal vacuum data on the full level

Lemma 137.54 (`st:fd208-3:datum`). Keep the original fibre, its
subspace topology, atlas and both induced forms. Slice smoothness of
the product suffices. No smoothness of the entire clock is required.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)

universe m
local notation "S" => 𝓘(ℝ,X)
variable {E H : Type*} {M : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

theorem leaf_constraints (s : J) :
    Initial.Constraints (d.space.slab.slice_metric s) (d.space.spacelike s).k :=
  fun p => ⟨d.maximal s p, (d.maximal_vacuum s).initial_divergence p,
    (d.maximal_vacuum s).scalar_eq_kLength_sq p⟩

/-- The labels of this datum are the actual points of the full fibre. -/
def datum (s : J) : MaximalData.{m} where
  M := Leaf J.toDomain t s
  countable := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  connected := (d.slice s).surjective.connectedSpace (d.slice s).continuous
  g := inducedField S I (Temporal.inclusion J.toDomain t s) g
  metric := d.space.slab.slice_metric s
  complete := d.complete s
  k := (d.space.spacelike s).k
  regular := (Tensor.regularOn_ofFormField_iff _).mp
    ((d.maximal_vacuum s).k_smooth Initial.basis)
  symmetric := (d.maximal_vacuum s).second_symmetric
  constraints := d.leaf_constraints s

theorem datum_metric (s : J) :
    (d.datum s).g = inducedField S I (Temporal.inclusion J.toDomain t s) g := rfl

theorem datum_second (s : J) : (d.datum s).k = (d.space.spacelike s).k := rfl

end Curvature.Development
