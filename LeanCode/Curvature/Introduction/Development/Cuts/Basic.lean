import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Introduction.Development.Shift
import Curvature.Geometry.IsometricPullbacks.Intrinsic
import Curvature.Geometry.InclusionScaling.Regular

/-!
# Closed initial intervals and intrinsic sizes on a cut

For `st:fe001-1:cuts`, pull the covariant derivative of the second
form through the leaf diffeomorphism. The Borel L² norm can be
infinite. In particular this argument needs no a priori estimates
on either side of the cut.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature

open Harmonic (X)

namespace Time.Forward

variable {J : Forward} (b : J) (hb : 0 < b.val)

def closedPrefix : Forward where
  toDomain := Time.Domain.closedInterval hb
  zero := left_mem_Icc.mpr hb.le
  nonneg := fun _ hx => hx.1
  positive := ⟨b.val,right_mem_Icc.mpr hb.le,hb⟩

theorem closedPrefix_carrier : (closedPrefix b hb).carrier = Icc 0 b.val := rfl

theorem closedPrefix_subset : (closedPrefix b hb).carrier ⊆ J.carrier :=
  J.connected.out J.zero b.property

end Time.Forward

namespace Temporal.Space

local notation "S" => 𝓘(ℝ,X)
variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ N]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    {g : BilinearField I M} {f : BilinearField I' N} {J K : Time.Domain}
    {t : M → ℝ} {u : N → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : K, ChartedSpace X (Leaf K u s)] [∀ s : K, IsManifold S ∞ (Leaf K u s)]

def secondDerivativeSize (h : Space I g J t) (s : J) : ℝ≥0∞ :=
  letI : SecondCountableTopology (Leaf J t s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let γ := h.slab.slice_metric s
  γ.tensorL2 (Tensor.covariantDerivative Initial.basis γ.toSmoothMetric
    (Tensor.ofFormField (h.spacelike s).k))

namespace CutMap

variable {h : Space I g J t} {k : Space I' f K u} (C : h.CutMap k)

theorem secondDerivativeSize_eq (s : K) :
    k.secondDerivativeSize s = h.secondDerivativeSize (C.index s) := by
  letI : SecondCountableTopology (Leaf J t (C.index s)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : SecondCountableTopology (Leaf K u s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have he := IsometricPullback.covariant_size (C.leaf s) (k.slab.slice_metric s)
    (h.slab.slice_metric (C.index s)) (C.metric s)
    ((k.spacelike s).k_regular Initial.basis) ((h.spacelike (C.index s)).k_regular Initial.basis)
    (IsometricPullback.form (C.leaf s) (C.second s)) 1
  rw [IsRiemannian.covJets_succ,IsRiemannian.covJets_zero,
    IsRiemannian.covJets_succ,IsRiemannian.covJets_zero] at he
  exact he

theorem radius (s : K) (ρ : ℝ) :
    letI : SecondCountableTopology (Leaf J t (C.index s)) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    letI : SecondCountableTopology (Leaf K u s) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    volumeRadius (k.slab.slice_metric s) ρ = volumeRadius (h.slab.slice_metric (C.index s)) ρ := by
  letI : SecondCountableTopology (Leaf J t (C.index s)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : SecondCountableTopology (Leaf K u s) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact IsometricPullback.volumeRadius_eq (C.leaf s) (k.slab.slice_metric s)
    (h.slab.slice_metric (C.index s)) (C.metric s) ρ

end CutMap
end Temporal.Space
end Curvature
