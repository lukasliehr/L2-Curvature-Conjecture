import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Tangent coordinates in the maximal atlas

Part 2, the differential assertion of `st:xb-010:chart-differential`.
The models are boundaryless and the charts need not be preferred charts.
The source and target can have different dimensions and carrier universes.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    {χ ξ : OpenPartialHomeomorph M E} {ψ : OpenPartialHomeomorph N F}
    {p : M}

set_option backward.isDefEq.respectTransparency false in
/-- The continuous linear isomorphism furnished by any smooth chart at a point of
its source. Both maps are the actual differentials. -/
def differential (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source) :
    TangentSpace 𝓘(ℝ, E) p ≃L[ℝ] E := by
  have hd := (contMDiffAt_of_mem_maximalAtlas hχ hp).mdifferentiableAt (by simp)
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  have he : χ.symm ∘ χ =ᶠ[𝓝 p] id :=
    eventuallyEq_of_mem (χ.open_source.mem_nhds hp) (fun _ hx => χ.left_inv hx)
  have he' : χ ∘ χ.symm =ᶠ[𝓝 (χ p)] id :=
    eventuallyEq_of_mem (χ.open_target.mem_nhds (χ.map_source hp)) (fun _ hx => χ.right_inv hx)
  refine ContinuousLinearEquiv.equivOfInverse (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ p)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ.symm (χ p)) ?_ ?_
  · apply ContinuousLinearMap.leftInverse_of_comp
    rw [← mfderiv_comp _ hi hd, he.mfderiv_eq, mfderiv_id]
  · apply ContinuousLinearMap.rightInverse_of_comp
    have H := he'.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    rw [mfderiv_comp_of_eq hd hi (χ.left_inv hp), χ.left_inv hp, mfderiv_id] at H
    exact H

theorem differential_apply (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source)
    (v : TangentSpace 𝓘(ℝ, E) p) :
    differential hχ hp v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ p v := rfl

theorem differential_symm_apply (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source)
    (u : E) : (differential hχ hp).symm u =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ.symm (χ p) u := rfl

/-- Coordinate vectors, for any basis of the model space. -/
def coordinateBasis (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source)
    {ι : Type*} (b : Basis ι ℝ E) : Basis ι ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  b.map (differential hχ hp).symm.toLinearEquiv

@[simp] theorem coordinateBasis_apply (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hp : p ∈ χ.source) {ι : Type*} (b : Basis ι ℝ E) (i : ι) :
    coordinateBasis hχ hp b i = (differential hχ hp).symm (b i) := rfl

/-- Differential of a map in any two smooth charts. -/
theorem coordinate_deriv (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source)
    (hψ : ψ ∈ maximalAtlas 𝓘(ℝ, F) ∞ N) {f : M → N} (hfp : f p ∈ ψ.source)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f p) (u : E) :
    fderiv ℝ (ψ ∘ f ∘ χ.symm) (χ p) u =
      differential hψ hfp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p ((differential hχ hp).symm u)) := by
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  have ho := (contMDiffAt_of_mem_maximalAtlas hψ hfp).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (χ.symm (χ p)) := by rwa [χ.left_inv hp]
  have ho' : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) ψ ((f ∘ χ.symm) (χ p)) := by
    rwa [Function.comp_apply, χ.left_inv hp]
  have H := mfderiv_comp (χ p) ho' (hf'.comp (χ p) hi)
  rw [mfderiv_eq_fderiv, mfderiv_comp (χ p) hf' hi] at H
  simp only [Function.comp_apply] at H
  rw [χ.left_inv hp] at H
  exact DFunLike.congr_fun H u

/-- The tangent transition is the ordinary derivative of the base transition. -/
theorem transition_apply (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source)
    (hξ : ξ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp' : p ∈ ξ.source) (u : E) :
    fderiv ℝ (ξ ∘ χ.symm) (χ p) u =
      differential hξ hp' ((differential hχ hp).symm u) := by
  have H := coordinate_deriv hχ hp hξ hp' (f := id) mdifferentiableAt_id u
  rw [mfderiv_id] at H
  exact H

/-- Fibre-coordinate changes and their inverses vary smoothly on overlaps. -/
theorem transition_smooth (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hξ : ξ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) :
    ContDiffOn ℝ ∞ (fderiv ℝ (ξ ∘ χ.symm)) (χ.target ∩ χ.symm ⁻¹' ξ.source) := by
  have ho := χ.isOpen_inter_preimage_symm ξ.open_source
  have H : ContDiffOn ℝ ∞ (ξ ∘ χ.symm) (χ.target ∩ χ.symm ⁻¹' ξ.source) := by
    apply ho.contDiffOn_iff.mpr
    intro z hz
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hξ hz.2).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hχ hz.1))
  exact H.fderiv_of_isOpen ho (by simp)

end Curvature.Atlas
