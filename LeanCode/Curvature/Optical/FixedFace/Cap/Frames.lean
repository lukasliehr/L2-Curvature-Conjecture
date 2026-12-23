import Curvature.Optical.FixedFace.Cap.Slots
import Curvature.Optical.FixedFace.Current.CylinderFrame
import Curvature.Optical.FixedFace.ProjectedPointwise

/-!
# The Sobolev pairs on the cuts of a fixed face

Definition `st:fd109-1:cap-spaces`. The cut `P_t` has the section metric in the full plane chart
`y ↦ Φ_t(v,y)`. The slice vectors along the cut have the frame `(V,e₁,e₂)` and the connection `∇^E`
of the ambient slice, the vectors of the cut have the frame `(e₁,e₂)` and the section connection,
and the vectors of the cylinder have the frame `(L,e₁,e₂)` and its Levi-Civita connection. These
frames give the restricted tensors `(T^*Σ_t)^{⊗r}`, the covectors `T^*P_t` and the cylinder forms
`T^*H ⊗ E`, whose derivatives are the three derivatives of the definition.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Projection

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {t : ℝ} (ht : t ∈ Icc 0 s)

local notation "𝓐" => C.cylinder v hs
local notation "D" => domain s

/-! ## The restriction to a cut -/

include ht in
theorem cut_mem (x : X) : ((t,x) : Base) ∈ domain s := ⟨ht,mem_univ _⟩

include ht in
theorem cut_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Base → F}
    (hf : ContDiffOn ℝ ∞ f (domain s)) : ContDiff ℝ ∞ fun x : X => f (t,x) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) fun x => cut_mem ht x

include ht in
/-- The derivative of a restriction to the cut. -/
theorem cut_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Base → F} {x : X}
    (hf : DifferentiableWithinAt ℝ f (domain s) (t,x)) (w : X) :
    fderiv ℝ (fun y : X => f (t,y)) x w = fderivWithin ℝ f (domain s) (t,x) (0,w) := by
  have hi : HasFDerivWithinAt (fun y : X => ((t,y) : Base)) (.inr ℝ ℝ X) univ x :=
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
  have h := hf.hasFDerivWithinAt.comp x hi fun y _ => cut_mem ht y
  rw [hasFDerivWithinAt_univ] at h
  exact DFunLike.congr_fun h.fderiv w

include ht in
theorem section_ortho (x : X) (a b : Fin 2) :
    (C.sections v hs t).g x ((𝓐).axes (t,x) a) ((𝓐).axes (t,x) b) = if a = b then 1 else 0 := by
  rw [C.sections_eq v hs ht,← C.cylinder_γ v hs (cut_mem ht x)]
  exact (𝓐).axes_ortho (cut_mem ht x) a b

/-! ## The three vector bundles -/

private def lower (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (E →L[ℝ] Form E) →L[ℝ] (E →L[ℝ] Form E) :=
  LinearMap.toContinuousLinearMap
    { toFun := Chart.koszul
      map_add' := fun u w => by
        ext a b c
        simp only [Chart.koszul_apply,add_apply]
        ring
      map_smul' := fun c w => by
        ext a b d
        simp only [Chart.koszul_apply,smul_apply,smul_eq_mul,RingHom.id_apply]
        ring }

theorem cylinder_Γ_smooth : ContDiffOn ℝ ∞ (𝓐).Γ D := by
  have hd := (𝓐).h_smooth.fderivWithin (m := ∞) (domain_unique hs) (by simp)
  have hi : ContDiffOn ℝ ∞ (fun z => ((𝓐).h z).inverse) D := fun z hz =>
    ((𝓐).h_invertible hz).contDiffAt_map_inverse.comp_contDiffWithinAt z ((𝓐).h_smooth z hz)
  exact ((ContinuousLinearMap.compL ℝ Base (Base →L[ℝ] ℝ) Base).contDiff.comp_contDiffOn
    hi).clm_comp ((lower Base).contDiff.comp_contDiffOn hd)

/-- The slice vectors along the cut, with the frame `(V,e₁,e₂)` and the ambient connection. -/
def sliceFrame : Moving ChartSpace (Fin 3) where
  metric x := B.g (C.faceIn v (t,x))
  form := slice B.toFramed (fun x => C.faceIn v (t,x)) univ
  frame i x := C.screenTriple v hs (t,x) i
  smooth_metric := cut_smooth ht ((Lapse.Framed.regular B.smooth_g).comp (C.faceIn_on v hs)
    (C.faceIn_maps v hs))
  smooth_form := by
    have hφ : ContDiff ℝ ∞ fun x : X => C.faceIn v (t,x) := cut_smooth ht (C.faceIn_on v hs)
    have hd : ContDiff ℝ ∞ (fderivWithin ℝ (fun x : X => C.faceIn v (t,x)) univ) := by
      rw [fderivWithin_univ]
      exact hφ.fderiv_right (by simp)
    have hΓ : ContDiff ℝ ∞ fun x : X => B.Γ (C.faceIn v (t,x)) :=
      cut_smooth ht (B.Γ_smooth.comp (C.faceIn_on v hs) (C.faceIn_maps v hs))
    exact (contDiff_const.clm_comp hΓ).clm_comp hd
  smooth_frame i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact cut_smooth ht (C.V_smooth.smooth.comp (C.faceIn_on v hs) (C.faceIn_maps v hs))
    · exact cut_smooth ht ((slope_smooth C v hs).clm_apply ((𝓐).axes_smooth j))
  symm x := (face_splitting C v hs (cut_mem ht x)).symm _ (cut_mem ht x)
  ortho x := C.screenTriple_ortho v hs (cut_mem ht x)
  complete x w := by
    have hz := cut_mem ht x
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((C.screenTriple_ortho v hs hz).expand (by simp) w).symm
    rw [(face_splitting C v hs hz).symm _ hz]
  compatible x X' w w' := by
    have hz := cut_mem ht x
    have hm : MapsTo (fun x : X => C.faceIn v (t,x)) univ (Lapse.slab S) := fun y _ =>
      C.faceIn_maps v hs (cut_mem ht y)
    have hd : DifferentiableWithinAt ℝ (fun x : X => C.faceIn v (t,x)) univ x :=
      ((cut_smooth ht (C.faceIn_on v hs)).differentiable (by simp) x).differentiableWithinAt
    have h := (splitting C hm hd uniqueDiffWithinAt_univ (mem_univ x)).compatible X' w w'
    rwa [fderivWithin_univ] at h

/-- The vectors of the cut, with the frame `(e₁,e₂)` and the section connection. -/
def sectionFrame : Moving X (Fin 2) where
  metric := (C.sections v hs t).g
  form := Chart.christoffel (C.sections v hs t).g
  frame i x := (𝓐).axes (t,x) i
  smooth_metric := (C.sections v hs t).smooth
  smooth_form := contDiffOn_univ.mp (C.sections v hs t).chart.smooth_christoffel
  smooth_frame := (𝓐).axes_section ht
  symm := (C.sections v hs t).symm
  ortho := C.section_ortho v hs ht
  complete x w := by
    rw [C.sections_eq v hs ht,← C.cylinder_γ v hs (cut_mem ht x)]
    exact (𝓐).axes_expand (cut_mem ht x) w
  compatible x := (C.sections v hs t).chart.compatible (mem_univ x)

/-- The vectors of the cylinder along the cut, with the frame `(L,e₁,e₂)` and the Levi-Civita
connection of the cylinder. -/
def ambientFrame : Moving Base (Fin 3) where
  metric x := (𝓐).h (t,x)
  form x := ((𝓐).Γ (t,x)).comp (.inr ℝ ℝ X)
  frame i x := (𝓐).frame (t,x) i
  smooth_metric := cut_smooth ht (𝓐).h_smooth
  smooth_form := (cut_smooth ht (C.cylinder_Γ_smooth v hs)).clm_comp contDiff_const
  smooth_frame i := cut_smooth ht ((𝓐).frame_smooth i)
  symm x := (𝓐).h_symm _
  ortho x := (𝓐).frame_ortho (cut_mem ht x)
  complete x w := ((𝓐).faceFrame.expand (cut_mem ht x) w).symm
  compatible x X' w w' := by
    have hz := cut_mem ht x
    rw [cut_deriv ht ((𝓐).h_diff hz)]
    exact (𝓐).faceFrame.compatible hz (0,X') w w'

/-! ## The bundles of the definition -/

/-- The bundle `(T^*Σ_t)^{⊗r}` restricted to the cut, with the ambient connection along the cut. -/
def restricted (r : ℕ) : CapBundle K (Fin r → Fin 3) :=
  (C.sliceFrame v hs ht).covariant (C.sections v hs t) (fun a x => (𝓐).axes (t,x) a)
    ((𝓐).axes_section ht) (C.section_ortho v hs ht) r

/-- The bundle `T^*P_t` with the section connection. -/
def cotangent : CapBundle K (Fin 1 → Fin 2) :=
  (C.sectionFrame v hs ht).covariant (C.sections v hs t) (fun a x => (𝓐).axes (t,x) a)
    ((𝓐).axes_section ht) (C.section_ortho v hs ht) 1

/-- The bundle `T^*H ⊗ E` restricted to the cut, with the connection D of the cylinder. -/
def cylinderForms : CapBundle K (Fin 2 → Fin 3) :=
  (C.ambientFrame v hs ht).maps (C.sliceFrame v hs ht) (C.sections v hs t)
    (fun a x => (𝓐).axes (t,x) a) ((𝓐).axes_section ht) (C.section_ortho v hs ht)

/-- The geometric norm of `H^{1/2}(P_t)` of a tensor of rank r on the slice vectors. -/
def sliceHalf {r : ℕ} (T : X → ChartSpace [×r]→L[ℝ] ℝ) : ℝ≥0∞ :=
  (C.restricted v hs ht r).half 2 ((C.sliceFrame v hs ht).entries T)

/-- The geometric norm of `H^{1/2}(P_t)` of a covector on the cut. -/
def screenHalf (T : X → X [×1]→L[ℝ] ℝ) : ℝ≥0∞ :=
  (C.cotangent v hs ht).half 2 ((C.sectionFrame v hs ht).entries T)

/-- The geometric norm of `H^{1/2}(P_t)` of a cylinder form with values in the slice vectors. -/
def formHalf (T : X → Base →L[ℝ] ChartSpace) : ℝ≥0∞ :=
  (C.cylinderForms v hs ht).half 2 ((C.ambientFrame v hs ht).mapEntries (C.sliceFrame v hs ht) T)

end Curvature.Optical.FixedFace.Charts
