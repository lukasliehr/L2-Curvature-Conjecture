import Curvature.Geometry.NormalProduct.Assembly.Product
import Curvature.Geometry.NormalProduct.Assembly.Embedding

/-!
# Normal product of a smooth temporal spacetime

Lemma `st:main:normal-product`. The construction starts at any
attained time of a nondegenerate interval. The forward-clock version
starts at zero. The same chosen orbits give the smooth product,
the inverse, the mixed derivative parametrization and its uniqueness.
No field equation or completeness assumption on the leaves is used.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {t : M → ℝ} {ι : N → M} [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [IsManifold 𝓘(ℝ,X) ∞ N]

local notation "S" => 𝓘(ℝ,X)

section Arbitrary

variable {J : Time.Domain}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t) (ht : SmoothScalar I t)
    (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s)

/-- Smoothness, topological embedding and injective differential
are stated separately to cover inclusions supplied by a temporal slab. -/
theorem normal_product (s₀ : J) (hι : ContMDiff S I ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hi : ∀ x, Function.Injective (mfderiv S I ι x)) (hr : range ι = {p | t p = s₀.val}) :
    ProductConclusion I g J t s₀ ι (fun z => h.trajectory ht hall (ι z.2) z.1) :=
  h.labelled_product ht hall (h.initialDiffeo s₀ hι hemb hi hr)

/-- The label space is the full initial leaf itself. -/
theorem leaf_product (s₀ : J) :
    ProductConclusion I g J t s₀ (Temporal.inclusion J t s₀)
      (fun z => h.trajectory ht hall z.2.val z.1) :=
  h.normal_product ht hall s₀ (h.slab.smooth s₀) (h.slab.embedding s₀)
    (h.slab.immersion s₀) (h.slab.levels s₀)

theorem embedding_product (s₀ : J) (hι : IsSmoothEmbedding S I ∞ ι)
    (hr : range ι = {p | t p = s₀.val}) :
    ProductConclusion I g J t s₀ ι (fun z => h.trajectory ht hall (ι z.2) z.1) :=
  h.normal_product ht hall s₀ hι.contMDiff hι.isEmbedding (embedding_injective hι) hr

theorem product_inverse (s₀ : J) (hι : ContMDiff S I ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hi : ∀ x, Function.Injective (mfderiv S I ι x)) (hr : range ι = {p | t p = s₀.val})
    (P : Parametrization I g J t (fun z : ℝ × N => h.trajectory ht hall (ι z.2) z.1)) (p : M) :
    P.homeo.symm p = (⟨t p,h.slab.values p⟩,(h.initialDiffeo s₀ hι hemb hi hr).symm
      (h.evaluate ht hall s₀ p)) :=
  h.inverse_formula ht hall (h.initialDiffeo s₀ hι hemb hi hr) P p

end Arbitrary

theorem forward_product {J : Time.Forward}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (h : Space I g J.toDomain t) (ht : SmoothScalar I t)
    (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s)
    (hι : IsSmoothEmbedding S I ∞ ι) (hr : range ι = {p | t p = 0}) :
    ProductConclusion I g J.toDomain t ⟨0,J.zero⟩ ι
      (fun z => h.trajectory ht hall (ι z.2) z.1) :=
  h.embedding_product ht hall ⟨0,J.zero⟩ hι hr

end Curvature.Temporal.Space
