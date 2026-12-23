import Curvature.Geometry.NormalLapse.Basic

/-!
# Changing the labels of a normal product

A diffeomorphism of the label manifold gives another normal product with the same spacetime. A
chart of the new labels is a chart of the old ones composed with the diffeomorphism, so the local
representatives do not change.
-/

open Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse

variable {E V H M N N' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace N'] [ChartedSpace H M]
    [ChartedSpace V N] [ChartedSpace V N']

variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M}

local notation "S" => 𝓘(ℝ,V)

variable [IsManifold 𝓘(ℝ,V) ∞ N] [IsManifold 𝓘(ℝ,V) ∞ N']

omit [IsManifold 𝓘(ℝ,V) ∞ N'] in
/-- The product with new labels. -/
theorem Product.relabel (P : Product (V := V) I g J t X) (Ψ : N' ≃ₘ^∞⟮S,S⟯ N) :
    Product (V := V) I g J t (fun z : ℝ × N' => X (z.1,Ψ z.2)) where
  dimension := P.dimension
  spatial := P.spatial
  metric := P.metric
  atlas := P.atlas
  clock := P.clock
  timelike := P.timelike
  embedding := P.embedding.comp
    ((Homeomorph.refl J).prodCongr Ψ.toHomeomorph).isEmbedding
  onto := P.onto.comp ((Homeomorph.refl J).prodCongr Ψ.toHomeomorph).surjective
  level s hs x := P.level s hs (Ψ x)
  chart χ hχ s hs x hx a ha := by
    let ζ : OpenPartialHomeomorph N N' := Ψ.symm.toHomeomorph.toOpenPartialHomeomorph
    let ξ : OpenPartialHomeomorph N V := ζ.trans χ
    have hξ : ξ ∈ maximalAtlas S ∞ N := by
      apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
      refine ⟨(contMDiffOn_of_mem_maximalAtlas hχ).comp Ψ.symm.contMDiff.contMDiffOn fun _ h => h.2,
        ?_⟩
      exact Ψ.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono
        fun _ h => h.1)
    have he₀ (y : N') : ζ (Ψ y) = y := Ψ.symm_apply_apply y
    have hs₀ {y : N'} (hy : y ∈ χ.source) : Ψ y ∈ ξ.source :=
      ⟨mem_univ _,show ζ (Ψ y) ∈ χ.source by rwa [he₀]⟩
    have he (y : N') : ξ (Ψ y) = χ y := congrArg χ (he₀ y)
    obtain ⟨R,hR⟩ := P.chart ξ hξ s hs (Ψ x) (hs₀ hx) a ha
    rw [he] at hR
    refine ⟨⟨R.D,R.f,R.isOpen,R.smooth,fun r hr y hy hd => ?_,fun r hr y hy hd => ?_,
      fun z hz => R.invertible z ⟨⟨hz.1.1,hz.1.2,mem_univ _⟩,hz.2⟩⟩,hR⟩
    · exact R.maps r hr (Ψ y) (hs₀ hy) (by rwa [he])
    · have h := R.agrees r hr (Ψ y) (hs₀ hy) (by rwa [he])
      rwa [he] at h
  velocity s hs x a ha := P.velocity s hs (Ψ x) a ha

end Curvature.NormalLapse
