import Curvature.Einstein.Cap.Collar.Product

/-!
# Relabelling the clock product near the given patch

A chart of the original labels and one of the product labels give
mutually inverse smooth coordinates near each cap point. Injectivity
ensures the local inverse gives the correct label for every point
of the patch that falls in its open coordinate domain.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)
variable {N M Q : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace Q] [ChartedSpace Space Q] {ε : ℝ} {A : Face N M ε}
    {J : Time.Domain} {t : M → ℝ} {Y : ℝ × Q → M} {c : J}

namespace ClockProduct

variable [IsManifold S ∞ N] [IsManifold S ∞ Q] {χ : OpenPartialHomeomorph N Space}
    {ξ : OpenPartialHomeomorph Q Space} {q : N} (P : ClockProduct J t Y)

omit [IsManifold S ∞ N] in
theorem forward_label (hχ : χ ∈ maximalAtlas S ∞ N) (hξ : ξ ∈ maximalAtlas S ∞ Q)
    (hq : q ∈ χ.source) (hx : P.patch A q ∈ ξ.source) :
    ∃ (f : Space → Space) (U : Set Space), IsOpen U ∧ χ q ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ y ∈ χ.source, χ y ∈ U → P.patch A y ∈ ξ.source ∧ f (χ y) = ξ (P.patch A y) := by
  let U := χ.target ∩ χ.symm ⁻¹' (P.patch A ⁻¹' ξ.source)
  have hc := P.patch_smooth A
  have ho : IsOpen U := χ.isOpen_inter_preimage_symm (ξ.open_source.preimage hc.continuous)
  refine ⟨ξ ∘ P.patch A ∘ χ.symm,U,ho,⟨χ.map_source hq,?_⟩,?_,?_⟩
  · simpa only [mem_preimage,χ.left_inv hq] using hx
  · exact contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hξ).comp
      (hc.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left))
      inter_subset_right)
  · intro y hy hu
    have hh : P.patch A (χ.symm (χ y)) ∈ ξ.source := hu.2
    exact ⟨by rwa [χ.left_inv hy] at hh,by simp only [Function.comp_apply,χ.left_inv hy]⟩

theorem inverse_label (hc : ∀ q, t (A.j q) = c.val)
    (hχ : χ ∈ maximalAtlas S ∞ N) (hξ : ξ ∈ maximalAtlas S ∞ Q)
    (hq : q ∈ χ.source) (hx : P.patch A q ∈ ξ.source) :
    ∃ (g : Space → Space) (U : Set Space), IsOpen U ∧ ξ (P.patch A q) ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ ∀ y, P.patch A y ∈ ξ.source → ξ (P.patch A y) ∈ U →
        y ∈ χ.source ∧ g (ξ (P.patch A y)) = χ y := by
  have hd := P.patch_local hc q
  let ψ := hd.localInverse
  let W := ψ.source ∩ ψ ⁻¹' χ.source
  have hw : IsOpen W := ψ.contMDiffOn.continuousOn.isOpen_inter_preimage
    ψ.open_source χ.open_source
  have hs : ContMDiffOn S S ∞ (χ ∘ ψ) W :=
    (contMDiffOn_of_mem_maximalAtlas hχ).comp (ψ.contMDiffOn.mono inter_subset_left)
      inter_subset_right
  have hm : P.patch A q ∈ W := by
    refine ⟨hd.localInverse_mem_source,?_⟩
    change hd.localInverse (P.patch A q) ∈ χ.source
    rwa [hd.localInverse_left_inv hd.localInverse_mem_target]
  let U := ξ.target ∩ ξ.symm ⁻¹' W
  refine ⟨(χ ∘ ψ) ∘ ξ.symm,U,ξ.isOpen_inter_preimage_symm hw,⟨ξ.map_source hx,?_⟩,?_,?_⟩
  · simpa only [mem_preimage,ξ.left_inv hx] using hm
  · exact contMDiffOn_iff_contDiffOn.mp
      (hs.comp ((contMDiffOn_symm_of_mem_maximalAtlas hξ).mono inter_subset_left) inter_subset_right)
  · intro y hy hu
    have hy' : ξ.symm (ξ (P.patch A y)) ∈ W := hu.2
    rw [ξ.left_inv hy] at hy'
    have he : ψ (P.patch A y) = y := P.patch_injective hc (hd.localInverse_right_inv hy'.1)
    have hh : ψ (P.patch A y) ∈ χ.source := hy'.2
    exact ⟨by rwa [he] at hh,by simp only [Function.comp_apply,ξ.left_inv hy,he]⟩

end ClockProduct
end Curvature.Einstein.Cap
