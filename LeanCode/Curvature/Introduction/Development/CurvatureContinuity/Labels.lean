import Curvature.Introduction.Development.EndCurvature
import Curvature.Introduction.Development.ProperEnd
import Curvature.Introduction.Development.CompactWindow
import Curvature.Geometry.IsometricPullbacks.Volume

/-!
# Curvature lengths and a fixed volume on the label space

For `st:fd208-1:curvature-continuity`, the ambient curvature is
evaluated along the normal product. Transport through the slice
isometries identifies both restricted and full L² norms, with a
single measure independent of time.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X volumeMeasure)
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

theorem continuous_curvature_labels :
    Continuous (fun z : J × D.M => d.curvatureLength z.1 (d.slice z.1 z.2)) := by
  let L := d.space.slab
  exact L.metric.continuous_observerNorm_regular d.product.homeo.continuous
    (fun z => L.unit (d.product.homeo z))
    (fun a => (L.normal_continuous a).comp d.product.homeo.continuous.continuousOn
      (fun _ hx => hx))
    (L.metric.regular_jetTensor d.space.atlas (Module.finBasis ℝ E) 0)

theorem continuous_second_labels (s : J) :
    Continuous (d.secondLength s ∘ d.slice s) :=
  (d.maximal_vacuum s).continuous_kLength.comp (d.slice s).continuous

private theorem initial_label_volume :
    volumeMeasure (d.product.riemannian d.space ⟨0,J.zero⟩) = volumeMeasure D.metric := by
  have he {a b : BilinearField S D.M} (ha : IsRiemannian S a) (hb : IsRiemannian S b)
      (h : a = b) : volumeMeasure ha = volumeMeasure hb := by subst b; rfl
  exact he _ _ d.initial_metric

variable [MeasurableSpace M] [BorelSpace M]

local instance countable_label_level (s : J) : SecondCountableTopology (Leaf J.toDomain t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem volume_slice_map (s : J) :
    (volumeMeasure D.metric).map (d.slice s) = d.volume s := by
  rw [← d.initial_label_volume, d.volume_eq _ s]
  exact IsometricPullback.volume_pushforward (d.slice s) (d.product.riemannian d.space s)
    (d.space.slab.slice_metric s) (d.product.metric_pullback d.space s).symm
    (EuclideanSpace.basisFun (Fin 3) ℝ)

theorem size_labels (s : J) (f : Leaf J.toDomain t s → ℝ) :
    eLpNorm (f ∘ d.slice s) 2 (volumeMeasure D.metric) = eLpNorm f 2 (d.volume s) := by
  have hm : MeasurableEmbedding (d.slice s) := (d.slice s).toHomeomorph.measurableEmbedding
  rw [← d.volume_slice_map, hm.eLpNorm_map_measure]

theorem size_labels_restrict (s : J) (f : Leaf J.toDomain t s → ℝ) (K : Set D.M) :
    eLpNorm (f ∘ d.slice s) 2 ((volumeMeasure D.metric).restrict K) =
      eLpNorm f 2 ((d.volume s).restrict (d.slice s '' K)) := by
  rw [← d.initial_label_volume, d.volume_eq _ s]
  exact IsometricPullback.eLpNorm_image (d.slice s) (d.product.riemannian d.space s)
    (d.space.slab.slice_metric s) (d.product.metric_pullback d.space s).symm
    (EuclideanSpace.basisFun (Fin 3) ℝ) K f 2

end Curvature.Development
