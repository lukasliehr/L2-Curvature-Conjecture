import Curvature.Green.Capacity.Chain.Patch

/-!
# Rotation of a coordinate cube

For `st:green:chain-poincare`, the chain may be given by arbitrarily
oriented Euclidean cubes. Absorb the orthogonal transformation into
the atlas chart. The mean is unchanged and the metric comparison
constant is identical.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green.Capacity.Patch

open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X}

theorem rotated (hχ : χ ∈ maximalAtlas I ∞ M) (Q : Cube) (U : X ≃ₗᵢ[ℝ] X)
    (ht : U '' Q.closed ⊆ χ.target) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hc : ∀ x ∈ U '' Q.closed, ∀ v, Λ⁻¹ * ‖v‖^2 ≤ Atlas.coefficients χ g x v v ∧
      Atlas.coefficients χ g x v v ≤ Λ * ‖v‖^2) :
    ∃ P : Patch g, P.Λ = Λ ∧ P.shape = Q ∧ P.region = χ.symm '' (U '' Q.box) ∧
      ∀ f : M → ℝ, P.mean f = (Q.side^3)⁻¹ * ∫ y in U '' Q.box, f (χ.symm y) := by
  let ψ := χ.transHomeomorph U.symm.toHomeomorph
  have he : ⇑ψ.symm = χ.symm ∘ U := rfl
  have ha : ψ ∈ maximalAtlas I ∞ M := by
    refine (mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨?_,?_⟩
    · exact U.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hχ)
    · rw [he]
      exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp
        U.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn Subset.rfl
  have hs : Q.closed ⊆ ψ.target := fun _ h => ht (mem_image_of_mem U h)
  have heq (x : X) (hx : x ∈ Q.closed) (v : X) :
      Atlas.coefficients ψ g x v v = Atlas.coefficients χ g (U x) (U v) (U v) := by
    have hu : U x ∈ χ.target := ht (mem_image_of_mem U hx)
    have hd := (contMDiffAt_symm_of_mem_maximalAtlas hχ hu).mdifferentiableAt (by simp)
    unfold Atlas.coefficients
    erw [he,mfderiv_comp (f := U) x hd U.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv,U.toContinuousLinearEquiv.hasFDerivAt.fderiv]
    rfl
  have hb (x : X) (hx : x ∈ Q.closed) (v : X) :
      Λ⁻¹ * ‖v‖^2 ≤ Atlas.coefficients ψ g x v v ∧
      Atlas.coefficients ψ g x v v ≤ Λ * ‖v‖^2 := by
    rw [heq x hx]
    simpa only [U.norm_map] using hc _ (mem_image_of_mem U hx) (U v)
  let P : Patch g := ⟨ψ,ha,Q,hs,Λ,hΛ,hb⟩
  refine ⟨P,rfl,rfl,?_,fun f => ?_⟩
  · rw [image_image]
    rfl
  rw [P.mean_eq]
  have hm := U.toHomeomorph.measurableEmbedding
  exact congrArg ((Q.side^3)⁻¹ * ·)
    ((U.measurePreserving.restrict_image_emb hm Q.box).integral_comp hm (f ∘ χ.symm))

end Curvature.Green.Capacity.Patch
