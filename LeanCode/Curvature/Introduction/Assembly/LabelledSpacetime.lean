import Curvature.Introduction.Development
import Curvature.Introduction.Propagation.Normal

/-!
# Clock spacetimes with a labelled initial embedding

Fields (1)–(3) of Definition 1.11 (`st:zp-s001:comparison`). No normal
product is chosen in advance. The normal product theorem, applied to
the prescribed embedding, supplies a development with the same metric,
clock and labels. Conversely every smooth development has these fields.
-/

open Filter Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)
open Temporal (Leaf Space inclusion)

local notation "S" => 𝓘(ℝ,X)

/-- The corestriction of an initial map to the full level at zero. -/
def Temporal.initialLeaf {M N : Type*} {J : Time.Forward} {t : M → ℝ} {ι : N → M}
    (h : range ι = {p | t p = 0}) (x : N) : Leaf J.toDomain t ⟨0,J.zero⟩ :=
  ⟨ι x,h.subset (mem_range_self x)⟩

/-- The smooth temporal and initial fields. The metric is oriented by
its clock. The spatial tensors in the last fields are those of the
full level at zero. -/
structure LabelledSpacetime (D : MaximalData) {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    (J : Time.Forward) (g : BilinearField I M) (t : M → ℝ) (ι : D.M → M)
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)] : Prop where
  space : Space I g J.toDomain t
  clock : SmoothScalar I t
  vacuum : space.slab.metric.toSmoothMetric.Vacuum
  cauchy : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s
  complete : ∀ s : J, (space.slab.slice_metric s).LengthComplete
  maximal : ∀ s : J, ∀ p : Leaf J.toDomain t s,
    Initial.trace (space.slab.slice_metric s) (space.spacelike s).k p = 0
  asymptotic : ∀ s : J, ∀ ε : ℝ, 0 < ε → ∃ K : Set (Leaf J.toDomain t s), IsCompact K ∧
    ∀ p : Leaf J.toDomain t s, p ∉ K → |lapse I g t p.val - 1| < ε
  smooth : ContMDiff S I ∞ ι
  embedding : Topology.IsEmbedding ι
  immersion : ∀ x, Function.Injective (mfderiv S I ι x)
  image : range ι = {p | t p = 0}
  initial_metric : inducedField S S (Temporal.initialLeaf image)
    (inducedField S I (inclusion J.toDomain t ⟨0,J.zero⟩) g) = D.g
  initial_second : inducedField S S (Temporal.initialLeaf image)
    (space.spacelike ⟨0,J.zero⟩).k = D.k

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]

namespace LabelledSpacetime

variable (h : LabelledSpacetime D I J g t ι)

/-- The normal trajectory through each prescribed label. -/
def product (z : ℝ × D.M) : M := h.space.trajectory h.clock h.cauchy (ι z.2) z.1

/-- The based normal product is a smooth diffeomorphism through both
attained ends and is the only normal parametrization with these labels. -/
theorem normal_product :
    Temporal.ProductConclusion I g J.toDomain t ⟨0,J.zero⟩ ι h.product :=
  h.space.normal_product h.clock h.cauchy ⟨0,J.zero⟩ h.smooth h.embedding h.immersion h.image

/-- The derived normalized maximal development of the same datum. -/
theorem development : Development D I J g t ι h.product := by
  have H := h.normal_product
  have he : H.1.map ⟨0,J.zero⟩ = Temporal.initialLeaf h.image :=
    funext fun x => Subtype.ext (H.2.2.1 x)
  refine ⟨h.space,h.vacuum,h.space.boundary_eq,h.cauchy,h.complete,h.maximal,h.asymptotic,
    H.1,H.2.2.1,?_,?_⟩
  · exact ((H.1.metric_pullback h.space ⟨0,J.zero⟩).trans (by rw [he])).trans h.initial_metric
  · exact ((H.1.second_pullback h.space ⟨0,J.zero⟩).trans (by rw [he])).trans h.initial_second

theorem development_smooth : h.development.Smooth := h.clock

include h in
/-- The causal test and the ambient formula for the second form, with
the covariant derivative of the unit normal in the ambient metric. -/
theorem orientation_second :
    (∀ (p : M) (v : TangentSpace I p), Causal.Future I g (normal I g t) p v ↔
      v ≠ 0 ∧ g p v v ≤ 0 ∧ g p (-gradient I g t p) v < 0) ∧
    ∀ (s : J) (p : Leaf J.toDomain t s) (u v : TangentSpace S p),
      (h.space.spacelike s).k p u v =
        -g p.val (h.space.slab.metric.vectorDerivative (normal I g t) p.val
          (mfderiv S I (inclusion J.toDomain t s) p u))
            (mfderiv S I (inclusion J.toDomain t s) p v) :=
  ⟨h.space.future_causal,fun s p u v => (h.space.ambient_second h.clock s p u v).2⟩

end LabelledSpacetime

namespace Development

variable {F : ℝ × D.M → M} (d : Development D I J g t ι F)

theorem labelled (hd : d.Smooth) : LabelledSpacetime D I J g t ι := by
  obtain ⟨hs,he,hi,hr⟩ := d.initial_embedding
  have hm : ⇑d.initialMap = Temporal.initialLeaf hr := funext fun x => Subtype.ext (d.initial x)
  have hp := d.initial_pullback
  rw [hm] at hp
  exact ⟨d.space,hd,d.vacuum,d.cauchy,d.complete,d.maximal,d.asymptotic,hs,he,hi,hr,hp.1,hp.2⟩

/-- The product of a smooth development is the one constructed from
its remaining fields. -/
theorem labelled_product (hd : d.Smooth) :
    EqOn F (d.labelled hd).product (J.carrier ×ˢ univ) := d.trajectory_eq hd

end Development

/-- A labelled clock spacetime is a smooth development with its product
forgotten. -/
theorem labelledSpacetime_iff : LabelledSpacetime D I J g t ι ↔
    ∃ (F : ℝ × D.M → M) (d : Development D I J g t ι F), d.Smooth :=
  ⟨fun h => ⟨h.product,h.development,h.clock⟩,fun ⟨_,d,hd⟩ => d.labelled hd⟩

end Curvature
