import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Introduction.Development.Slabs.Ambient
import Curvature.Introduction.Development.AtlasCut
import Curvature.Geometry.IsometricPullbacks.Volume

/-!
# Maximal slabs of a smooth development

For `st:fd208-1:slabs-cutoffs`, compare the full leaves using the
diffeomorphism forgetting membership in the cut. In particular the
physical low bounds on the ambient curvature and volume radius apply
unchanged to the induced slab, also at either of its endpoints.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature.Development

open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold leafDiffeomorph)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth)
    {a b : ℝ} (hab : a < b) (hK : Icc a b ⊆ J.carrier)

/-- The observer and spatial lengths on the slab use the original
tensors at the same ambient point. -/
theorem slab_lengths :
    let K := Time.Domain.closedInterval hab
    let C := TimeCut.restrict d.space (K := K) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
    let B := d.maximal_slab hd hab hK
    ∀ s : K,
      let r : J := K.inclusion hK s
      let e := leafDiffeomorph (t := t) (K := K) (J := J.toDomain) hK s
      (∀ m n (A : Tensor.Field X (Leaf J.toDomain t r) m n) p,
        (B.level s).spatial.tensorNorm (IsometricPullback.pull e A p) =
          (d.space.slab.slice_metric r).tensorNorm (A (e p))) ∧
      (B.level s).kLength = d.secondLength r ∘ e ∧
      (fun p : Leaf K (restricted t K) s => B.curvatureLength p.val) = d.curvatureLength r ∘ e := by
  intro K C B s r e
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
  have H (m n : ℕ) := IsometricPullback.tensorNorm (r := m) (s := n) e
    (B.level s).spatial (d.space.slab.slice_metric r)
    (C.leaf_isometry d.space hK s).symm
  refine ⟨H,?_,funext fun p => C.curvature_length d.space hK p.val 0⟩
  funext p
  have hk := IsometricPullback.form e (C.leaf_second d.space d.product hK s)
  change (B.level s).spatial.tensorNorm
    (Tensor.ofFormField ((C.temporalSpace d.space hK).spacelike s).k p) = _
  rw [hk]
  exact H 0 2 _ p

variable [MeasurableSpace M] [BorelSpace M]

theorem slab_sizes :
    let K := Time.Domain.closedInterval hab
    let C := TimeCut.restrict d.space (K := K) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
    let B := d.maximal_slab hd hab hK
    ∀ s : K,
      let r : J := K.inclusion hK s
      let e := leafDiffeomorph (t := t) (K := K) (J := J.toDomain) hK s
      (B.volume s).map e = d.volume r ∧ B.v s = d.radius r ∧
      B.kL4 s = eLpNorm (d.secondLength r) 4 (d.volume r) ∧
      B.ambientSize s (B.curvature s) 2 = d.curvatureSize r := by
  intro K C B s r e
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
  letI : SecondCountableTopology (Leaf J.toDomain t r) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : SecondCountableTopology (Leaf K (restricted t K) s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hi := (C.leaf_isometry d.space hK s).symm
  have hm : (B.volume s).map e = d.volume r :=
    IsometricPullback.volume_pushforward e (B.level s).spatial (d.space.slab.slice_metric r)
      hi (EuclideanSpace.basisFun (Fin 3) ℝ)
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  obtain ⟨_,hk,hc⟩ := d.slab_lengths hd hab hK s
  refine ⟨hm,IsometricPullback.volumeRadius_eq e (B.level s).spatial
    (d.space.slab.slice_metric r) hi 1,?_,?_⟩
  · change eLpNorm (B.level s).kLength 4 (B.volume s) = eLpNorm _ _ (d.volume r)
    rw [hk,← hm,he.eLpNorm_map_measure]
  · change eLpNorm (fun p : Leaf K (restricted t K) s => B.curvatureLength p.val) 2 (B.volume s) =
      eLpNorm (d.curvatureLength r) 2 (d.volume r)
    rw [hc,← hm,he.eLpNorm_map_measure]

end Curvature.Development
