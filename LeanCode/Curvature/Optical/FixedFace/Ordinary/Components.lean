import Curvature.Optical.FixedFace.Combinations
import Curvature.Optical.FixedFace.Ordinary.Slab

/-!
# Lengths of face fields in screen components

For `st:first-optical:fixed-ordinary:energy`. In an orthonormal basis of a section the length of a
face field, of its derivative along L and of its section gradient are the square sums of the slab
tensor and of `∇^P` over the corresponding screen pair. An inequality between continuous lengths
on the open time interval extends to both caps.
-/

open Filter Function Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq arrayNorm_reindex)
open Heat.Plane (X)
open PlaneEnergy (form)
open Projection
open Sharp.Frame (SlabField Smooth)

/-- An inequality on the open time interval extends to the caps by continuity. -/
theorem le_strip {s : ℝ} (hs : 0 < s) {f g : Base → ℝ} (hf : ContinuousOn f (domain s))
    (hg : ContinuousOn g (domain s)) (h : ∀ z, z.1 ∈ Ioo 0 s → f z ≤ g z) :
    ∀ z ∈ domain s, f z ≤ g z := by
  intro z hz
  have hc : z ∈ closure (Ioo 0 s ×ˢ (univ : Set X)) := by
    rw [closure_prod_eq,closure_Ioo hs.ne,closure_univ]
    exact hz
  have hs' : Ioo 0 s ×ˢ (univ : Set X) ⊆ domain s := prod_mono Ioo_subset_Icc_self subset_rfl
  exact ContinuousWithinAt.closure_le hc ((hf z hz).mono hs') ((hg z hz).mono hs')
    fun y hy => h y hy.1

/-- The constant tensor of rank zero. -/
def zeroth : ℝ →L[ℝ] ChartSpace [×0]→L[ℝ] ℝ :=
  (continuousMultilinearCurryFin0 ℝ ChartSpace ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem zeroth_apply (x : ℝ) (w : Fin 0 → ChartSpace) : zeroth x w = x := rfl

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {z : Base} {r : ℕ}

local notation "𝓗" => C.plane v hs

/-- The restriction of a slab function to the face. -/
def onFace (f : ChartPoint → ℝ) : SlabField 0 0 := C.faceField v fun p => zeroth (f p)

/-- The section gradient `d_P f` of a slab function on the face. -/
def sectionGradient (f : ChartPoint → ℝ) : SlabField 0 1 := C.faceField v fun p => one (B.dx f p)

theorem onFace_eq (f : ChartPoint → ℝ) : C.onFace v f = scalar fun z => f (C.faceIn v z) :=
  C.faceField_scalar v f

section Basis

variable {e : Fin 2 → X}
  (he : ∀ i j, ((C.plane v hs).P z.1).g z.2 (e i) (e j) = if i = j then 1 else 0)

include he

theorem length_face (R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ) :
    (𝓗).length (C.faceField v R) z = arrayNorm fun w : Fin r → Fin 2 =>
      R (C.faceIn v z) fun i => slope C v z (e (w i)) :=
  (norm_array he _).trans (congrArg arrayNorm (funext fun w => C.form_faceField v R z (e ∘ w)))

theorem length_onFace (f : ChartPoint → ℝ) :
    (𝓗).length (C.onFace v f) z = |f (C.faceIn v z)| := by
  rw [onFace,C.length_face v hs he,arrayNorm,Fintype.sum_unique]
  exact Real.sqrt_sq_eq_abs _

theorem length_one (a : ChartPoint → ChartSpace →L[ℝ] ℝ) :
    (𝓗).length (C.faceField v fun p => one (a p)) z =
      arrayNorm fun i => a (C.faceIn v z) (slope C v z (e i)) := by
  rw [C.length_face v hs he,← arrayNorm_reindex (Equiv.funUnique (Fin 1) (Fin 2)).symm]
  rfl

theorem length_two (Q : ChartPoint → Form ChartSpace) :
    (𝓗).length (C.faceField v fun p => two (Q p)) z = arrayNorm fun p : Fin 2 × Fin 2 =>
      Q (C.faceIn v z) (slope C v z (e p.1)) (slope C v z (e p.2)) := by
  rw [C.length_face v hs he,← arrayNorm_reindex (finTwoArrowEquiv (Fin 2)).symm]
  rfl

end Basis

/-- On the face the derivative along L is `∇^P_L`. -/
theorem DL_face {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ} (hR : ContDiffOn ℝ ∞ R (Lapse.slab S))
    (hz : z ∈ domain s) : (𝓗).DL (C.faceField v R) z =
      C.faceField v (fun p => C.nablaP R p (L B C.U p)) z := by
  refine form_ext fun w => ?_
  rw [DL_cov,C.cov_faceField v hs hR hz,C.form_faceField]
  have hn : (𝓗).n z = B.n (C.faceIn v z) := rfl
  have hp := (B.n_pos (C.faceIn_maps v hs hz)).ne'
  have hd : fderivWithin ℝ (C.faceIn v) (domain s) z (((𝓗).n z)⁻¹,0) = L B C.U (C.faceIn v z) := by
    have h : (((𝓗).n z)⁻¹,(0:X)) = ((𝓗).n z)⁻¹ • ((1:ℝ),(0:X)) := by simp
    rw [h,map_smul,C.faceIn_time v hs hz,smul_smul,hn,inv_mul_cancel₀ hp,one_smul]
  rw [hd]

/-- On the face the section gradient is `∇^P` in the section directions. -/
theorem gradient_face {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ}
    (hR : ContDiffOn ℝ ∞ R (Lapse.slab S)) (hz : z ∈ domain s) (u : X) (w : Fin r → X) :
    form ((𝓗).gradient (C.faceField v R) z) (Fin.cons u w) =
      C.nablaP R (C.faceIn v z) (0,slope C v z u) fun i => slope C v z (w i) := by
  rw [← form_insert,gradient_cov,C.cov_faceField v hs hR hz,C.faceIn_space v hs hz]
  rfl

end Charts
end Curvature.Optical.FixedFace
