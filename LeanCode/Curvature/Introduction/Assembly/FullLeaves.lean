import Curvature.Introduction.Development.Basic

/-!
# Full leaves of a normalized development

Lemma 1.15 (`st:ff001-1:leaves`). The corestriction of the normal
product to a full level is smooth even for a `C¹` clock. It is onto
by the inverse projections, so the level is connected and its leaf
distance is finite and complete. At time zero it is the corestricted
initial inclusion.
-/

open Filter Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf inclusion)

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

include d in
theorem leaf_connected (s : J) : ConnectedSpace (Leaf J.toDomain t s) :=
  (d.product.bijective s).surjective.connectedSpace (d.product.map_smooth d.space s).continuous

/-- The map `d.product.map s` sends a label `x` to `X(s,x)` with its
clock identity. The last three equations concern the initial time. -/
theorem full_leaves :
    (∀ (s : J) (x : D.M), (d.product.map s x).val = F (s.val,x) ∧ t (F (s.val,x)) = s.val) ∧
    (∀ s : J, ContMDiff S S ∞ (d.product.map s) ∧ Function.Surjective (d.product.map s) ∧
      ∃ _ : ConnectedSpace (Leaf J.toDomain t s),
        letI : MetricSpace (Leaf J.toDomain t s) := (d.space.slab.slice_metric s).metric
        CompleteSpace (Leaf J.toDomain t s)) ∧
    inclusion J.toDomain t ⟨0,J.zero⟩ ∘ d.product.map ⟨0,J.zero⟩ = ι ∧
    inducedField S S (d.product.map ⟨0,J.zero⟩)
      (inducedField S I (inclusion J.toDomain t ⟨0,J.zero⟩) g) = D.g ∧
    inducedField S S (d.product.map ⟨0,J.zero⟩) (d.space.spacelike ⟨0,J.zero⟩).k = D.k := by
  refine ⟨fun s x => ⟨rfl,d.product.level s.val s.property x⟩,fun s =>
    ⟨d.product.map_smooth d.space s,(d.product.bijective s).surjective,d.leaf_connected s,?_⟩,
    funext d.initial,d.initial_pullback⟩
  exact (d.space.slab.slice_metric s).length_complete (d.complete s)

end Curvature.Development
