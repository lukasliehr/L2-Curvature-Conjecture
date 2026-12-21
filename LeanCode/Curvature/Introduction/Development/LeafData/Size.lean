import Curvature.Introduction.Development.Datum
import Curvature.Introduction.Development.Atlas
import Curvature.Introduction.Size

/-!
# The exceptional compact set and initial size of a full fibre

For `st:classical-assembly:leaf-data`, evaluate a weighted chart
window at the chosen time. The leaf as a labelled datum uses the
same Borel volume as the subspace carrying its geometric tensors.
The identities allow infinite extended norms.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)

private theorem intrinsicSize_borel {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [m : MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {a b : BilinearField S Y} (hg : IsRiemannian S a)
    (hk : Coarea.RegularTensor S Initial.basis ∞ (Tensor.ofFormField b)) (n : ℕ) :
    hg.intrinsicSize hk n =
      (letI : MeasurableSpace Y := borel Y
       letI : BorelSpace Y := ⟨rfl⟩
       hg.intrinsicSize hk n) := by
  have he : m = borel Y := BorelSpace.measurable_eq
  subst m
  rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

theorem datum_af (ha : d.Admissible) (s : J) : (d.datum s).AsymptoticallyFlat :=
  ha.leaf s

theorem datum_P_zero (s : J) :
    (d.datum s).P 0 =
      (d.datum s).metric.tensorL2 ((d.datum s).metric.ricciJetTensor 0) +
      (d.datum s).metric.tensorL2 (Tensor.covariantDerivative Initial.basis
        (d.datum s).metric.toSmoothMetric (Tensor.ofFormField (d.space.spacelike s).k)) :=
  (d.datum s).P_zero

variable [MeasurableSpace M] [BorelSpace M]

local instance datum_countable (s : J) : SecondCountableTopology (Leaf J.toDomain t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- Identify the Borel size with the same intrinsic size used by
recovery on the original leaf, at every order. -/
theorem datum_P (s : J) (m : ℕ) :
    (d.datum s).P m = (d.maximal_vacuum s).spatial.intrinsicSize
      ((d.maximal_vacuum s).k_smooth Initial.basis).coarea m :=
  (intrinsicSize_borel (d.maximal_vacuum s).spatial
    ((d.maximal_vacuum s).k_smooth Initial.basis).coarea m).symm

theorem datum_P_zero_volume (s : J) :
    (d.datum s).P 0 =
      eLpNorm (fun x => (d.space.slab.slice_metric s).tensorNorm
        ((d.space.slab.slice_metric s).ricciJetTensor 0 x)) 2 (d.volume s) +
      eLpNorm (fun x => (d.space.slab.slice_metric s).tensorNorm
        (Tensor.covariantDerivative Initial.basis (d.space.slab.slice_metric s).toSmoothMetric
          (Tensor.ofFormField (d.space.spacelike s).k) x)) 2 (d.volume s) := by
  rw [d.datum_P,IsRiemannian.intrinsicSize_zero]
  rfl

end Curvature.Development
