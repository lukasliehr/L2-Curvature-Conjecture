import Curvature.Geometry.LocalInverse
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Inverting in sphere charts

Part 12, Lemma 84.2 (`st:fm119-1:sphere-inverse`), local step. The two
manifolds have the same finite-dimensional model space. The open domain
for the inverse function theorem stays in both chart domains. Regularity
on this whole domain comes from the manifold chain rule.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.Angular

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold 𝓘(ℝ, H) ∞ M] [IsManifold 𝓘(ℝ, H) ∞ N]
local notation "I" => 𝓘(ℝ, H)

private def smoothChart (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ, H) ∞ M]
    (x : M) : PartialDiffeomorph 𝓘(ℝ, H) 𝓘(ℝ, H) M H ∞ where
  __ := chartAt H x
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

/-- Smooth maps between manifolds with a common finite-dimensional model
and injective differential everywhere are local diffeomorphisms. -/
theorem localDiffeomorph_of_injective_mfderiv {f : M → N}
    (hf : ContMDiff I I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I I f x)) :
    IsLocalDiffeomorph I I ∞ f := by
  intro x
  let c := chartAt H x
  let d := chartAt H (f x)
  let g := d ∘ f ∘ c.symm
  let O := c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source)
  have hopen : IsOpen O := c.continuousOn_symm.isOpen_inter_preimage
    c.open_target (d.open_source.preimage hf.continuous)
  have hx : x ∈ c.source := mem_chart_source H x
  have hy : f x ∈ d.source := mem_chart_source H (f x)
  have h₀ : c x ∈ O := ⟨c.map_source hx, by simpa [mem_preimage, c.left_inv hx] using hy⟩
  have hc : ContMDiffOn I I ∞ c.symm c.target := contMDiffOn_chart_symm
  have hd : ContMDiffOn I I ∞ d d.source := contMDiffOn_chart
  have hg : ContDiffOn ℝ ∞ g O := contMDiffOn_iff_contDiffOn.mp <|
    hd.comp (hf.comp_contMDiffOn (hc.mono inter_subset_left)) inter_subset_right
  have hderiv : Function.Injective (fderiv ℝ g (c x)) := by
    have h := hinj x
    rw [((hf x).mdifferentiableAt (by simp)).mfderiv] at h
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at h
    exact h
  obtain ⟨e, he, hx', heO, he₁, he₂⟩ :=
    smoothLocalInverse_of_injective hopen h₀ hg (by simp) hderiv
  let ψ : PartialDiffeomorph I I H H ∞ := {
    __ := e
    contMDiffOn_toFun := he₁.contMDiffOn
    contMDiffOn_invFun := he₂.contMDiffOn }
  let Φ := ((smoothChart H x).trans ψ).trans (smoothChart H (f x)).symm
  have heq (z) (hz : z ∈ c.source) : e (c z) = d (f z) := by
    rw [he]
    simp only [g, Function.comp_apply, c.left_inv hz]
  refine ⟨Φ, ?_, ?_⟩
  · exact ⟨⟨hx, hx'⟩, show e (c x) ∈ d.target from (heq x hx).symm ▸ d.map_source hy⟩
  · intro z hz
    have hz₁ : z ∈ c.source := hz.1.1
    have hz₂ : c z ∈ O := heO hz.1.2
    have hz₃ : f z ∈ d.source := by
      have h := hz₂.2
      simpa only [mem_preimage, c.left_inv hz₁] using h
    change f z = d.symm (e (c z))
    rw [heq z hz₁, d.left_inv hz₃]

end Curvature.Angular
