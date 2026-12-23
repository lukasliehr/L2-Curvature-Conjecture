import Curvature.Optical.MassiveShear.Differentiation.SplitRegular
import Curvature.Optical.MassiveShear.ShearRow
import Curvature.Optical.PhaseSlab.SecondForm

/-!
# Regularity of the localized fields

For Theorem `st:a19-shear-sector:comparison`. The traceless shear is jointly smooth and the split
has jointly continuous spatial and angular derivatives of every order up to both caps. The cutoff
does not depend on the angle, so the same holds for `X° = ιX + (1-ι)χ̂` and `Y° = ι(χ̂-X)`.
-/

open Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open AngularGeometry (two)
open AngularGeometry.PositivePhase (JointTensor tensorIn base)
open Differentiation (Reg sliced_prod)
open Parabolic (SpatialRegular)
open PhaseSlab (chiHat)
open Sharp (X)

section Patches

variable {S : ℝ}

/-- Jointly smooth tensors have all spatial and angular derivatives over the patches. -/
theorem Geometry.joint_patch (G : Geometry S) {r : ℕ}
    {T : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ} (hT : G.phase.JointTensor T) :
    PatchReg S T := fun P n => by
  refine .of_smooth (uniqueDiffOn_Icc G.pos) (isOpen_univ.prod isOpen_interior) ?_
  have h₁ := hT (chartAt Space (0 : Space)) (chart_mem_maximalAtlas 0) P.ψ P.atlas
  have h₂ : ContDiff ℝ ∞ fun z : ℝ × Space × X => ((z.1,z.2.1),z.2.2) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  refine (ContDiffOn.comp h₁ h₂.contDiffOn fun z hz => ?_).congr fun z hz => ?_
  · exact ⟨AngularGeometry.NormalSlab.mem_patchK.mpr ⟨hz.1,mem_univ _⟩,
      (P.inside (P.subset (interior_subset hz.2.2))).1,mem_univ _⟩
  · change _ = AngularGeometry.pull (AngularGeometry.NormalSlab.frame (chartAt Space (0 : Space))
      (z.1,z.2.1)).inverse (T (z.1,z.2.1) (P.ψ.symm z.2.2))
    rw [AngularGeometry.NormalSlab.frame_space,ContinuousLinearMap.inverse_id]
    rfl

namespace PatchReg

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T T' : ℝ × Space → Sphere → F}

theorem add (h : PatchReg S T) (h' : PatchReg S T') : PatchReg S fun p θ => T p θ + T' p θ :=
  fun P n => (h P n).add (sliced_prod (isOpen_univ.prod isOpen_interior)) (h' P n)

/-- Multiplication by a smooth function of the position. -/
theorem smul (h : PatchReg S T) (hS : 0 < S) {c : Space → ℝ} (hc : ContDiff ℝ ∞ c) :
    PatchReg S fun p θ => c p.2 • T p θ := fun P n => by
  have h₁ : ContDiff ℝ ∞ fun z : ℝ × Space × X => c z.2.1 :=
    hc.comp (contDiff_fst.comp contDiff_snd)
  exact (Reg.of_smooth (uniqueDiffOn_Icc hS) (isOpen_univ.prod isOpen_interior)
    h₁.contDiffOn).bilinear (sliced_prod (isOpen_univ.prod isOpen_interior))
      (ContinuousLinearMap.lsmul ℝ ℝ) (h P n)

/-- At a fixed point of the slab the field is smooth in the angle. -/
theorem contMDiff (h : PatchReg S T) (hS : 0 < S) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    ContMDiff (𝓡 2) 𝓘(ℝ,F) ∞ (T p) := fun θ => by
  let ψ := chartAt X θ
  have hψ : ψ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere := chart_mem_maximalAtlas θ
  have hθ : θ ∈ ψ.source := mem_chart_source X θ
  have h₁ := Reg.slice (sliced_prod (isOpen_univ.prod ψ.open_target))
    (fun n => h.chart hS hψ n) (z := (p.1,p.2,ψ θ)) ⟨hp,mem_univ _,ψ.map_source hθ⟩
  have h₂ : ContDiffAt ℝ ∞ (fun y : X => T p (ψ.symm y)) (ψ θ) :=
    h₁.comp (ψ θ) (contDiff_const.prodMk contDiff_id).contDiffAt
  refine (h₂.contMDiffAt.comp θ (contMDiffAt_of_mem_maximalAtlas hψ hθ)).congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds hθ] with w hw
  exact congrArg (T p) (ψ.left_inv hw).symm

/-- At a fixed angle the field is continuous on the closed slab. -/
theorem angle_continuousOn (h : PatchReg S T) (hS : 0 < S) (θ : Sphere) :
    ContinuousOn (fun p => T p θ) (Icc 0 S ×ˢ (univ : Set Space)) := by
  let ψ := chartAt X θ
  have hθ : θ ∈ ψ.source := mem_chart_source X θ
  have h₁ := (h.chart hS (chart_mem_maximalAtlas θ) 0).cont
  have h₂ : Continuous fun p : ℝ × Space => (p.1,p.2,ψ θ) := by fun_prop
  refine (h₁.comp h₂.continuousOn fun p hp => ⟨hp.1,mem_univ _,ψ.map_source hθ⟩).congr
    fun p _ => ?_
  exact congrArg (T p) (ψ.left_inv hθ).symm

end PatchReg

end Patches

namespace Localized

open Buffer (Step)

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {φ : Step} {S h η Λ A I₀ C R Cₑ : ℝ}
    (L : Localized T prof φ S h η Λ A I₀ C R Cₑ)

/-- The traceless shear and the residual over the patches. -/
theorem shear_patch : PatchReg S (fun p θ => two (chiHat L.phase p θ)) ∧
    PatchReg S (L.residual L.U) := by
  have h := L.toGeometry.joint_patch (chiHat_screen L.phase).smooth
  refine ⟨h,?_⟩
  have h₁ := h.add (L.split.patchReg.1.smul L.pos (contDiff_const (c := (-1:ℝ))))
  exact fun P n => (h₁ P n).congr (sliced_prod (isOpen_univ.prod isOpen_interior)) fun z _ =>
    (sub_eq_add_neg _ _).trans (congrArg _ (neg_one_smul ℝ _).symm)

/-- The localized fields over the patches. -/
theorem fields_patch : PatchReg S L.bounded ∧ PatchReg S L.rest :=
  ⟨(L.split.patchReg.1.smul L.pos L.buffer.ι_smooth).add
      (L.shear_patch.1.smul L.pos (contDiff_const.sub L.buffer.ι_smooth)),
    L.shear_patch.2.smul L.pos L.buffer.ι_smooth⟩

/-- The localized fields are continuous in `(t,x,ω)` together with all spatial and angular
derivatives, in every chart of the sphere and at both time caps. -/
theorem fields_regular {ψ : OpenPartialHomeomorph Sphere X}
    (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere) :
    SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
        (fun z => L.bounded (z.1,z.2.1) (ψ.symm z.2.2)) ∧
      SpatialRegular ⊤ (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target))
        (fun z => L.rest (z.1,z.2.1) (ψ.symm z.2.2)) :=
  ⟨Reg.spatialRegular fun n => L.fields_patch.1.chart L.pos hψ n,
    Reg.spatialRegular fun n => L.fields_patch.2.chart L.pos hψ n⟩

end Localized

end Curvature.Optical.MassiveShear
