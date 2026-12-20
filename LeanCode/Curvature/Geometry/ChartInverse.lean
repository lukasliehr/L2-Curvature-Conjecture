import Curvature.Geometry.LocalInverse
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Local inverses in manifold charts

Lemma 134.4, `st:fm205-1:chart-inverse`, part20.tex lines 1609–1636.
The source and target can have different finite-dimensional model spaces.
The differential in the preferred charts is the manifold derivative by
definition, since the model sets for the two boundaryless manifolds are full.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Curvature

private def chartDiffeomorph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) k M] (p : M) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M E k where
  __ := chartAt E p
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace F N] {k : ℕ∞ω}
  [IsManifold 𝓘(ℝ, E) k M] [IsManifold 𝓘(ℝ, F) k N]

/-- At every positive order, a bijective differential gives a local
diffeomorphism of the same order. Its source and target are open. -/
theorem chart_inverse {f : M → N} {p : M} (hk : 1 ≤ k)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) k f)
    (hdf : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) k f p := by
  let c := chartAt E p
  let d := chartAt F (f p)
  let O := c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source)
  let G := d ∘ f ∘ c.symm
  have hc : p ∈ c.source := mem_chart_source _ _
  have hd : f p ∈ d.source := mem_chart_source _ _
  have hO : IsOpen O := c.continuousOn_symm.isOpen_inter_preimage
    c.open_target (d.open_source.preimage hf.continuous)
  have hp : c p ∈ O := ⟨c.map_source hc, by simpa only [mem_preimage, c.left_inv hc] using hd⟩
  have h₁ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) k c.symm c.target := contMDiffOn_chart_symm
  have h₂ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) k d d.source := contMDiffOn_chart
  have hG : ContDiffOn ℝ k G O := contMDiffOn_iff_contDiffOn.mp
    (h₂.comp (hf.comp_contMDiffOn (h₁.mono inter_subset_left)) inter_subset_right)
  have hj : Function.Bijective (fderiv ℝ G (c p)) := by
    rw [((hf p).mdifferentiableAt (zero_lt_one.trans_le hk).ne').mfderiv] at hdf
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at hdf
    exact hdf
  let L := LinearEquiv.ofBijective (fderiv ℝ G (c p)).toLinearMap hj
  obtain ⟨e, he, hp', hs, he₁, he₂⟩ :=
    smoothLocalInverse_of_linearEquiv hO hp hG hk (L := L) rfl
  let ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F k :=
    { __ := e
      contMDiffOn_toFun := he₁.contMDiffOn
      contMDiffOn_invFun := he₂.contMDiffOn }
  let Φ := ((chartDiffeomorph E p).trans ψ).trans (chartDiffeomorph F (f p)).symm
  have heq (x : M) (hx : x ∈ c.source) : e (c x) = d (f x) := by
    rw [he]
    simp only [G, Function.comp_apply, c.left_inv hx]
  refine ⟨Φ, ⟨⟨hc, hp'⟩, ?_⟩, ?_⟩
  · change e (c p) ∈ d.target
    rw [heq p hc]
    exact d.map_source hd
  · intro x hx
    have hxc : x ∈ c.source := hx.1.1
    have hxO : c x ∈ O := hs hx.1.2
    have hxd : f x ∈ d.source := by
      simpa only [mem_preimage, c.left_inv hxc] using hxO.2
    change f x = d.symm (e (c x))
    rw [heq x hxc, d.left_inv hxd]

end Curvature
