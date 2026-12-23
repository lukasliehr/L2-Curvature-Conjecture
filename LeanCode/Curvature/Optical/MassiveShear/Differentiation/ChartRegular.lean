import Curvature.Optical.MassiveShear.Differentiation.PatchField
import Curvature.Optical.MassiveShear.FixedTime

/-!
# Regularity of the split fields in all charts

For `st:a19-massive-shear:differentiation`. Regularity over the patches gives regularity in every
chart of the sphere, since the transitions are smooth. At a fixed time the fields are smooth screen
tensors in all product charts of space and angle.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open AngularGeometry.NormalSlab (frame)
open AngularGeometry.PositivePhase (SliceField)
open Differentiation (Reg Sliced sliced_prod)
open Heat.Parameter (Time)
open Sharp (X)

/-- A field on the slab depending on the angle has all spatial and angular derivatives over the
patches. -/
def PatchReg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : ℝ)
    (T : ℝ × Space → Sphere → F) : Prop :=
  ∀ (P : Patch) (n : ℕ), Reg (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ interior P.K)) n
    fun z => T (z.1,z.2.1) (P.ang z.2.2)

/-- Regularity over the patches is regularity in every chart of the sphere. -/
theorem PatchReg.chart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : ℝ} (hS : 0 < S)
    {T : ℝ × Space → Sphere → F} (h : PatchReg S T) {ψ : OpenPartialHomeomorph Sphere X}
    (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere) (n : ℕ) :
    Reg (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ ψ.target)) n fun z => T (z.1,z.2.1) (ψ.symm z.2.2) := by
  refine .of_local fun z hz => ?_
  obtain ⟨P,hθ,hK⟩ := Patch.exists (ψ.symm z.2.2)
  let σ : X → X := P.ψ ∘ ψ.symm
  have ho := ψ.isOpen_inter_preimage_symm P.ψ.open_source
  have hσ : ContDiffOn ℝ ∞ σ (ψ.target ∩ ψ.symm ⁻¹' P.ψ.source) := Slab.transition hψ P.atlas
  let O : Set X := (ψ.target ∩ ψ.symm ⁻¹' P.ψ.source) ∩ σ ⁻¹' interior P.K
  have hO : IsOpen O := hσ.continuousOn.isOpen_inter_preimage ho isOpen_interior
  have hz' : z.2.2 ∈ O := ⟨⟨hz.2.2,hθ⟩,mem_interior_iff_mem_nhds.mpr hK⟩
  have hU : Sliced (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ O)) := sliced_prod (isOpen_univ.prod hO)
  refine ⟨Icc 0 S ×ˢ ((univ : Set Space) ×ˢ O),⟨hz.1,mem_univ _,hz'⟩,?_,?_⟩
  · have h₁ : (univ : Set ℝ) ×ˢ ((univ : Set Space) ×ˢ O) ∈ 𝓝 z :=
      (isOpen_univ.prod (isOpen_univ.prod hO)).mem_nhds ⟨mem_univ _,mem_univ _,hz'⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h₁,self_mem_nhdsWithin] with w h₂ h₃
    exact ⟨h₃.1,h₂.2⟩
  · have h₁ : ContDiffOn ℝ ∞ (fun w : ℝ × Space × X => (w.2.1,σ w.2.2))
        (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ O)) :=
      (contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
        (hσ.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun w hw => hw.2.2.1)
    have h₂ : Reg (Icc 0 S ×ˢ ((univ : Set Space) ×ˢ O)) n
        fun w : ℝ × Space × X => (w.2.1,σ w.2.2) :=
      .of_smooth (uniqueDiffOn_Icc hS) (isOpen_univ.prod hO) h₁
    refine ((h P n).substitute hU h₂ fun w hw => ⟨hw.1,mem_univ _,hw.2.2.2⟩).congr hU
      fun w hw => ?_
    exact congrArg (T (w.1,w.2.1)) (P.ψ.left_inv hw.2.2.1.2).symm

/-- Smooth tensors pulled back by smooth maps. -/
theorem contDiffOn_pull {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ} {s : Set E} {A : E → V →L[ℝ] V}
    {f : E → V [×r]→L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun q => AngularGeometry.pull (A q) (f q)) s := by
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin r => V) (fun _ : Fin r => V) ℝ
  have hC := ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := fun _ : Fin r => V →L[ℝ] V)
    (F := (V [×r]→L[ℝ] ℝ) →L[ℝ] V [×r]→L[ℝ] ℝ) C
  have h : ContDiff ℝ ∞ (fun B : V →L[ℝ] V => C (fun _ => B)) :=
    hC.comp (contDiff_pi.mpr fun _ => contDiff_id)
  exact (h.comp_contDiffOn hA).clm_apply hf

/-- The inverse of the differential of a product chart of space. -/
theorem frame_ambient {χ : OpenPartialHomeomorph Space Space}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space) (t : ℝ) {y : Space} (hy : y ∈ χ.target) :
    (frame χ (t,χ.symm y)).inverse =
      (ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ χ.symm y) := by
  have hx : χ.symm y ∈ χ.source := χ.map_target hy
  have h₁ : DifferentiableAt ℝ χ.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt (χ.open_target.mem_nhds hy)
      ).contDiffAt.differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ χ (χ.symm y) :=
    (contMDiffAt_of_mem_maximalAtlas hχ hx).contDiffAt.differentiableAt (by simp)
  have h₃ : (fderiv ℝ χ (χ.symm y)).comp (fderiv ℝ χ.symm y) = .id ℝ Space := by
    rw [← fderiv_comp y h₂ h₁]
    have h₄ : χ ∘ χ.symm =ᶠ[𝓝 y] id :=
      mem_of_superset (χ.open_target.mem_nhds hy) fun w hw => χ.right_inv hw
    rw [h₄.fderiv_eq,fderiv_id]
  have h₅ : (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ (χ.symm y) : Space →L[ℝ] Space) =
      fderiv ℝ χ (χ.symm y) := mfderiv_eq_fderiv
  refine ContinuousLinearMap.ext fun w => ?_
  refine (AngularGeometry.NormalSlab.frame_injective (p := (t,χ.symm y)) hχ hx).injective ?_
  rw [AngularGeometry.NormalSlab.frame_inverse (p := (t,χ.symm y)) hχ hx]
  refine Prod.ext rfl ?_
  change w.2 = (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ (χ.symm y) : Space →L[ℝ] Space)
    (fderiv ℝ χ.symm y w.2)
  rw [h₅]
  exact (DFunLike.congr_fun h₃ w.2).symm

variable {S : ℝ} {G : Geometry S} {r : ℕ} {T : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ}

/-- At a fixed time the regular screen tensors are smooth in all product charts. -/
theorem PatchReg.slice (h : PatchReg S T) {t : ℝ} (ht : t ∈ Icc 0 S)
    (hs : ∀ x θ, AngularGeometry.pull (G.phase.proj (t,x) θ) (T (t,x) θ) = T (t,x) θ) :
    G.phase.SliceField t fun x θ => T (t,x) θ where
  smooth χ hχ ψ hψ := by
    have h₁ : ContDiffOn ℝ ∞ (fun q : Space × X => T (t,q.1) (ψ.symm q.2)) (univ ×ˢ ψ.target) :=
      fun q hq => (Reg.slice (sliced_prod (isOpen_univ.prod ψ.open_target))
        (fun n => h.chart G.pos hψ n) (z := (t,q)) ⟨ht,hq⟩).contDiffWithinAt
    have h₂ : ContDiffOn ℝ ∞ χ.symm χ.target :=
      (contMDiffOn_symm_of_mem_maximalAtlas hχ).contDiffOn
    have h₃ : ContDiffOn ℝ ∞ (fun q : Space × X => T (t,χ.symm q.1) (ψ.symm q.2))
        (χ.target ×ˢ (ψ.target ∩ ψ.symm ⁻¹' univ)) :=
      h₁.comp ((h₂.comp contDiffOn_fst fun q hq => hq.1).prodMk contDiffOn_snd)
        fun q hq => ⟨mem_univ _,hq.2.1⟩
    have h₄ : ContDiffOn ℝ ∞ (fun q : Space × X =>
        (ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ χ.symm q.1))
          (χ.target ×ˢ (ψ.target ∩ ψ.symm ⁻¹' univ)) := by
      have h₅ := (h₂.fderiv_of_isOpen (m := ∞) χ.open_target (by simp)).comp
        (contDiffOn_fst (s := χ.target ×ˢ (ψ.target ∩ ψ.symm ⁻¹' univ))) fun q hq => hq.1
      exact (ContinuousLinearMap.prodₗᵢ ℝ).contDiff.comp_contDiffOn
        ((contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ Space)).prodMk
          (h₅.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ Space))))
    refine (ContDiffOn.congr (contDiffOn_pull h₄ h₃) fun q hq => ?_)
    rw [frame_ambient hχ t hq.1]
  screen x θ _ := hs x θ

end Curvature.Optical.MassiveShear
