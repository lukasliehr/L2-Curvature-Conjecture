import Curvature.Harmonic.Chart
import Curvature.Geometry.LocalInverse

/-!
# Inverting smooth chart maps on open subsets

For `st:fd019-3:image`, use the preferred manifold chart at an
interior point. The inverse theorem is applied to an open subset
of its target, so the total map needs no regularity off the prescribed
source. Injectivity identifies those local inverses on their overlaps.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.PointedImage

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {W : Set M} {f : M → X} {q : M}

/-- A smooth local section whose values stay in W. -/
private theorem section_at (ho : IsOpen W) (hf : ContMDiffOn I I ∞ f W) (hq : q ∈ W)
    (hd : (mfderiv I I f q).IsInvertible) :
    ∃ ψ : X → M, ContMDiffAt I I ∞ ψ (f q) ∧
      ∀ᶠ y in 𝓝 (f q), ψ y ∈ W ∧ f (ψ y) = y := by
  let c := chartAt X q
  let O := c.target ∩ c.symm ⁻¹' W
  let F := f ∘ c.symm
  have hc : q ∈ c.source := mem_chart_source X q
  have hO : IsOpen O := c.continuousOn_symm.isOpen_inter_preimage c.open_target ho
  have hx : c q ∈ O := ⟨c.map_source hc, by rwa [mem_preimage,c.left_inv hc]⟩
  have hcs : ContMDiffOn I I ∞ c.symm c.target := contMDiffOn_chart_symm
  have hF : ContDiffOn ℝ ∞ F O :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp (hcs.mono inter_subset_left) inter_subset_right)
  have hi : Function.Injective (fderiv ℝ F (c q)) := by
    have hj := hd.injective
    rw [((hf.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)).mfderiv] at hj
    simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ] at hj
    exact hj
  obtain ⟨e,he,hx',hs,_,hi'⟩ := smoothLocalInverse_of_injective hO hx hF (by simp) hi
  have hy : f q ∈ e.target := by
    have heq : e (c q) = f q := by rw [he,show F (c q) = f (c.symm (c q)) from rfl,c.left_inv hc]
    exact heq ▸ e.map_source hx'
  refine ⟨c.symm ∘ e.symm,?_,?_⟩
  · have hψ := hcs.comp (contMDiffOn_iff_contDiffOn.mpr hi')
      (fun _ hz => (hs (e.map_target hz)).1)
    exact hψ.contMDiffAt (e.open_target.mem_nhds hy)
  · filter_upwards [e.open_target.mem_nhds hy] with y hy'
    refine ⟨(hs (e.map_target hy')).2,?_⟩
    change F (e.symm y) = y
    rw [← he,e.right_inv hy']

theorem open_image (ho : IsOpen W) (hf : ContMDiffOn I I ∞ f W)
    (hd : ∀ q ∈ W, (mfderiv I I f q).IsInvertible) : IsOpen (f '' W) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨ψ,_,hψ⟩ := section_at ho hf hq (hd q hq)
  exact mem_of_superset hψ fun y hy => ⟨ψ y,hy.1,hy.2⟩

/-- A bijective chart map with invertible derivative is a member of
the smooth maximal atlas. The forward function is unchanged. -/
theorem chart_of_bijOn [Nonempty M] {T : Set X} (ho : IsOpen W) (ht : IsOpen T)
    (hf : ContMDiffOn I I ∞ f W) (hd : ∀ q ∈ W, (mfderiv I I f q).IsInvertible)
    (hb : BijOn f W T) :
    ∃ χ : OpenPartialHomeomorph M X, χ ∈ maximalAtlas I ∞ M ∧ χ.source = W ∧
      χ.target = T ∧ EqOn χ f χ.source := by
  let g := Function.invFunOn f W
  have hleft : LeftInvOn g f W := hb.injOn.leftInvOn_invFunOn
  have hg : ContMDiffOn I I ∞ g T := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := hb.surjOn hy
    obtain ⟨ψ,hψ,hsec⟩ := section_at ho hf hq (hd q hq)
    apply ContMDiffAt.contMDiffWithinAt
    apply hψ.congr_of_eventuallyEq
    filter_upwards [hsec] with z hz
    exact (congrArg g hz.2.symm).trans (hleft hz.1)
  let χ : OpenPartialHomeomorph M X := {
    toFun := f
    invFun := g
    source := W
    target := T
    map_source' := hb.mapsTo
    map_target' := hb.surjOn.mapsTo_invFunOn
    left_inv' := hleft
    right_inv' := hb.surjOn.rightInvOn_invFunOn
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := hg.continuousOn
    open_source := ho
    open_target := ht }
  exact ⟨χ,χ.mem_maximalAtlas_of_contMDiffOn hf hg,rfl,rfl,eqOn_refl _ _⟩

end Curvature.Harmonic.PointedImage
