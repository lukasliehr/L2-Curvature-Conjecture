import Curvature.Introduction.Development.VolumeUpper
import Curvature.Introduction.Development.Controlled
import Curvature.Geometry.IsometricPullbacks.Volume

/-!
# Initial identification of the volume radius

Lemma 120.24 (`st:fb181-3:initial-volume`). The order-zero
fibre is identified with the original labels by the same smooth
map that gives the pullback of its metric. The proof uses the
development alone, including for the upper bound at every time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

local instance countable (s : J) : SecondCountableTopology (Leaf J.toDomain t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

include d in
omit [MeasurableSpace M] [BorelSpace M] in
theorem full_leaf_nonempty (s : J) : Nonempty (Leaf J.toDomain t s) :=
  D.nonempty.map (d.slice s)

theorem radius_upper (s : J) :
    d.radius s ≤ ENNReal.ofReal (4*π/3) ∧ d.radius s < ⊤ ∧ (d.radius s).toReal ≤ 4*π/3 :=
  letI := d.full_leaf_nonempty s
  volumeRadius.upper (d.space.slab.slice_metric s)

theorem initial_radius :
    d.radius ⟨0,J.zero⟩ = volumeRadius D.metric 1 :=
  (IsometricPullback.volumeRadius_eq d.initialMap D.metric
    (d.space.slab.slice_metric ⟨0,J.zero⟩) d.initial_pullback.1 1).symm

theorem initial_volume_radius :
    (∀ s : J, Nonempty (Leaf J.toDomain t s) ∧ d.radius s ≤ ENNReal.ofReal (4*π/3)) ∧
    d.radius ⟨0,J.zero⟩ = volumeRadius D.metric 1 :=
  ⟨fun s => ⟨d.full_leaf_nonempty s,(d.radius_upper s).1⟩,d.initial_radius⟩

end Curvature.Development
