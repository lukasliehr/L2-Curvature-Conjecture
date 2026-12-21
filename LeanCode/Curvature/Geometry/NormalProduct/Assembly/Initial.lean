import Curvature.Geometry.Temporal.Parametrization

/-!
# Initial labels on an arbitrary full leaf

For `st:main:normal-product`, smoothness and injectivity of the
differential of the initial inclusion pass to its corestriction.
The latter is bijective and between three-dimensional boundaryless
manifolds, hence is a smooth diffeomorphism.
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
    {J : Time.Domain} {t : M → ℝ} {ι : N → M}

local notation "S" => 𝓘(ℝ,X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Space I g J t)

def initialDiffeo (s : J) (hι : ContMDiff S I ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hi : ∀ x, Function.Injective (mfderiv S I ι x)) (hr : range ι = {p | t p = s.val}) :
    N ≃ₘ^∞⟮S,S⟯ Leaf J t s := by
  let f : N → Leaf J t s := fun x => ⟨ι x,show ι x ∈ {p | t p = s.val} by
    rw [← hr]; exact mem_range_self x⟩
  have hf : ContMDiff S S ∞ f := h.corestrict hι
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ hxy => hemb.injective (congrArg Subtype.val hxy),fun p => ?_⟩
    obtain ⟨x,hx⟩ := (show p.val ∈ range ι by rw [hr]; exact p.property)
    exact ⟨x,Subtype.ext hx⟩
  have hd (x : N) : Function.Bijective (mfderiv S S f x) := by
    have hc : mfderiv S I ι x =
        (mfderiv S I (Temporal.inclusion J t s) (f x)).comp (mfderiv S S f x) :=
      mfderiv_comp _ ((h.slab.smooth s).mdifferentiable (by simp) _)
        (hf.mdifferentiable (by simp) x)
    have h₀ : Function.Injective (mfderiv S S f x) := by
      intro u v huv
      apply hi x
      rw [hc]
      exact congrArg (mfderiv S I (Temporal.inclusion J t s) (f x)) huv
    letI := tangent_finite S x
    letI := tangent_finite S (f x)
    exact ⟨h₀,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv S S f x).toLinearMap) (by rw [tangent_finrank,tangent_finrank])).mp h₀⟩
  exact IsLocalDiffeomorph.diffeomorphOfBijective
    (fun x => chart_inverse (by simp) hf (hd x)) hb

omit [IsManifold I ∞ M] in
theorem initialDiffeo_apply (s : J) (hι : ContMDiff S I ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hi : ∀ x, Function.Injective (mfderiv S I ι x)) (hr : range ι = {p | t p = s.val}) (x : N) :
    (h.initialDiffeo s hι hemb hi hr x).val = ι x := rfl

end Curvature.Temporal.Space
