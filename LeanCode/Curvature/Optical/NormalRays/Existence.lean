import Curvature.Optical.NormalRays.Cutoff
import Curvature.Optical.Flow.Bounded

/-!
# A joint ray family on the full normal slab

Lemma `st:fd031-1:ray-existence`. Start the bounded flow at the
smooth signed seed. Its momentum stays on the plateau of the cutoff,
so both equations are the original Hamilton equations. Compose the
open flow extension with the seed in a parameter chart at each cap.
-/

open Filter Set Manifold IsManifold
open scoped Curvature.Optical.Slab Manifold ContDiff Topology
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Sphere Space)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

variable {B : NormalBounds} (D : NormalData B) (σ : Sign)

local notation "I" => Icc 0 B.L

def start (z : Space × Sphere) : State := (z.1,D.initialMomentum σ z)

theorem start_smooth : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,State) ∞ (D.start σ) := by
  rw [show 𝓘(ℝ,Model) = 𝓘(ℝ,Space).prod (𝓡 2) from modelWithCornersSelf_prod]
  exact contMDiff_fst.prodMk_space (D.initialMomentum_smooth σ)

private theorem from_flow {V : ℝ × State → State} {Z : ℝ × ℝ × State → State}
    {K : ℝ} (h : BoundedFlow 0 B.L K V Z) (π : State →L[ℝ] Space) :
    Slab.SmoothParam Model I (fun z : ℝ × Space × Sphere => π (Z (z.1,0,D.start σ z.2))) := by
  obtain ⟨U,ho,hm,hu⟩ := h.smooth
  intro χ hχ t ht x hx
  let a := fun z : ℝ × Model => (z.1,(0:ℝ),D.start σ (χ.symm z.2))
  have hc : ContDiffOn ℝ ∞ (D.start σ ∘ χ.symm) χ.target :=
    contMDiffOn_iff_contDiffOn.mp ((D.start_smooth σ).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hχ))
  have hd : ContDiffOn ℝ ∞ a (univ ×ˢ χ.target) :=
    contDiffOn_fst.prodMk (contDiffOn_const.prodMk
      (hc.comp contDiffOn_snd fun _ hz => hz.2))
  have he : a (t,χ x) ∈ U := hm ⟨ht,left_mem_Icc.mpr B.time_pos.le,mem_univ _⟩
  exact ⟨(univ ×ˢ χ.target) ∩ a ⁻¹' U,π ∘ Z ∘ a,
    hd.continuousOn.isOpen_inter_preimage (isOpen_univ.prod χ.open_target) ho,
    ⟨⟨mem_univ _,χ.map_source hx⟩,he⟩,π.contDiff.comp_contDiffOn
      (hu.comp (hd.mono inter_subset_left) fun _ hz => hz.2),.rfl⟩

theorem ray_existence : Nonempty (D.Rays σ) := by
  obtain ⟨c⟩ := shell_cutoff B
  obtain ⟨Z,h⟩ := bounded_flow B.time_pos (c.smooth_field D σ) (ShellCutoff.speed_nonneg B)
    (fun t ht z => (c.bounds D σ ht z.1 z.2).1)
  let Y := fun z : ℝ × Space × Sphere => Z (z.1,0,D.start σ z.2)
  have h₀ : (0:ℝ) ∈ I := left_mem_Icc.mpr B.time_pos.le
  have hi (y : Space) (w : Sphere) : Y (0,y,w) = D.start σ (y,w) := h.initial 0 h₀ _
  have hd (t : ℝ) (ht : t ∈ I) (y : Space) (w : Sphere) :
      HasDerivWithinAt (fun r => Y (r,y,w)) (c.field D σ (t,Y (t,y,w))) I t :=
    (h.solution 0 h₀ (D.start σ (y,w))).hasDerivWithinAt t ht
  have hp (t : ℝ) (ht : t ∈ I) (y : Space) (w : Sphere) :
      ‖(Y (t,y,w)).2‖ ∈ Icc B.rMinus B.rPlus := by
    refine momentum_bounds (P := fun r => (Y (r,y,w)).2)
      (V := fun r => (c.field D σ (r,Y (r,y,w))).2)
      (fun r hr => (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasDerivWithinAt r
        (hd r hr y w)) (fun r hr => (c.bounds D σ hr _ _).2) ?_ ht
    rw [hi]
    exact D.initialMomentum_bound σ y w
  have he (t : ℝ) (ht : t ∈ I) (y : Space) (w : Sphere) :
      HasDerivWithinAt (fun r => Y (r,y,w)) (D.field σ (t,Y (t,y,w))) I t :=
    (hd t ht y w).congr_deriv (c.agrees D σ _ _ (hp t ht y w))
  exact ⟨⟨fun z => (Y z).1,fun z => (Y z).2,
    from_flow D σ h (ContinuousLinearMap.fst ℝ Space Space),
    from_flow D σ h (ContinuousLinearMap.snd ℝ Space Space),
    fun t ht y w => norm_pos_iff.mp (B.rMinus_pos.trans_le (hp t ht y w).1),
    fun y w => congrArg Prod.fst (hi y w),fun y w => congrArg Prod.snd (hi y w),
    fun t ht y w => (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivWithinAt t
      (he t ht y w),
    fun t ht y w => (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasDerivWithinAt t
      (he t ht y w)⟩⟩

end Curvature.Optical.NormalData
