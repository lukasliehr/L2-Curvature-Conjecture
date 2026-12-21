import Curvature.Geometry.Temporal.Evolution
import Curvature.Geometry.TimeCut.LeafGeometry
import Curvature.Geometry.Causal
import Curvature.Introduction.End

/-!
# Normalized maximal developments with fixed initial labels

Definition 137.3 (`st:main:development`). The spacetime, clock,
initial inclusion and product are given explicitly. The initial forms
are specified on the labels. The pullback identities below recover
the statement formulated on the full initial fibre.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)
open Temporal (Leaf Space Parametrization ambient)

local notation "S" => 𝓘(ℝ,X)

structure Development (D : MaximalData) {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    (J : Time.Forward) (g : BilinearField I M) (t : M → ℝ) (ι : D.M → M) (F : ℝ × D.M → M)
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)] : Prop where
  space : Space I g J.toDomain t
  vacuum : space.slab.metric.toSmoothMetric.Vacuum
  boundary : I.boundary M = ⋃ s ∈ J.ends, t ⁻¹' {s}
  cauchy : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s
  complete : ∀ s : J, (space.slab.slice_metric s).LengthComplete
  maximal : ∀ s : J, ∀ p : Leaf J.toDomain t s,
    Initial.trace (space.slab.slice_metric s) (space.spacelike s).k p = 0
  asymptotic : ∀ s : J, ∀ ε : ℝ, 0 < ε → ∃ K : Set (Leaf J.toDomain t s), IsCompact K ∧
    ∀ p : Leaf J.toDomain t s, p ∉ K → |lapse I g t p.val - 1| < ε
  product : Parametrization I g J.toDomain t F
  initial : ∀ x, F (0,x) = ι x
  initial_metric : product.metric 0 = D.g
  initial_second : product.second space 0 = D.k

namespace Development
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

def Smooth (_d : Development D I J g t ι F) : Prop := SmoothScalar I t

def initialMap (d : Development D I J g t ι F) : D.M ≃ₘ^∞⟮S,S⟯ Leaf J.toDomain t ⟨0,J.zero⟩ :=
  d.product.diffeo d.space ⟨0,J.zero⟩

theorem initial_val (x : D.M) : (d.initialMap x).val = ι x := d.initial x

include d in
theorem initial_embedding :
    ContMDiff S I ∞ ι ∧ Topology.IsEmbedding ι ∧
    (∀ x, Function.Injective (mfderiv S I ι x)) ∧ range ι = {p | t p = 0} := by
  have he : ι = ambient F 0 := (funext d.initial).symm
  rw [he]
  refine ⟨d.product.smooth _ J.zero,d.product.leaf_embedding ⟨0,J.zero⟩,
    d.product.immersion _ J.zero,?_⟩
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact d.product.level 0 J.zero x
  · intro hp
    obtain ⟨x,hx⟩ := d.initialMap.surjective (⟨p,hp⟩ : Leaf J.toDomain t ⟨0,J.zero⟩)
    exact ⟨x,congrArg Subtype.val hx⟩

theorem initial_pullback :
    inducedField S S d.initialMap (inducedField S I (Temporal.inclusion J.toDomain t ⟨0,J.zero⟩) g) =
      D.g ∧ inducedField S S d.initialMap (d.space.spacelike ⟨0,J.zero⟩).k = D.k :=
  ⟨(d.product.metric_pullback d.space ⟨0,J.zero⟩).symm.trans d.initial_metric,
    (d.product.second_pullback d.space ⟨0,J.zero⟩).symm.trans d.initial_second⟩

theorem mean_zero (s : J) (x : D.M) : d.product.mean d.space s x = 0 :=
  (d.product.mean_leaf d.space s x).trans (d.maximal s _)

theorem maximal_lapse (s : J) (x : D.M) :
    Harmonic.laplacian (d.product.riemannian d.space s) (lapse I g t ∘ ambient F s) x =
      lapse I g t (F (s.val,x)) *
        Initial.normSq (d.product.riemannian d.space s) (d.product.second d.space s.val) x :=
  d.product.maximal_lapse d.space d.vacuum d.mean_zero s x

theorem volume_eq (s r : J) :
    Harmonic.volumeMeasure (d.product.riemannian d.space s) =
      Harmonic.volumeMeasure (d.product.riemannian d.space r) :=
  d.product.maximal_volume d.space d.mean_zero s r

end Development
end Curvature
