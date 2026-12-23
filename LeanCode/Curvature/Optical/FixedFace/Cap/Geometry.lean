import Curvature.Optical.FixedFace.Cap.Frames

/-!
# The lengths and the derivatives of the cap bundles

Definition `st:fd109-1:cap-spaces`. The components of the three bundles have the induced fibre
length, and the components of their gradients are those of the ambient derivative `∇^E` along the
cut, of the section derivative `∇^P` and of the derivative D of the cylinder. Both sides are the
product rule in the frames, since a derivative along a cut is the derivative along the face in the
direction `(0,e_a)`.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

section Constant

open Heat.Plane (X)
open PlaneEnergy (form)
open Projection (vec ten ten_rule)
open Sharp.Frame (SlabField Smooth)

/-- The derivative of a tensor on fixed vectors. -/
theorem Moving.ten_const {κ E : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Moving E κ) {r : ℕ} {T : X → E [×r]→L[ℝ] ℝ} (hT : ContDiff ℝ ∞ T)
    (x Y : X) (w : Fin r → E) : ten M.form univ T x Y w =
      fderiv ℝ (fun y => T y w) x Y - ∑ i, T x (update w i (M.form x Y (w i))) := by
  have h := ten_rule (γ := M.form) (x := x) uniqueDiffWithinAt_univ
    (hT.differentiable (by simp) x).differentiableWithinAt
    (Y := fun i _ => w i) (fun _ => differentiableWithinAt_const _) Y
  have hv (i : Fin r) : vec M.form univ (fun _ => w i) x Y = M.form x Y (w i) := by
    rw [vec,fderivWithin_const_apply,zero_apply,zero_add]
  simp only [hv,fderivWithin_univ] at h
  exact eq_sub_of_add_eq h.symm

variable {K s : ℝ} (H : PlaneEnergy K s) {z : Cylinder.Base}

theorem shift_space (z : Cylinder.Base) (Y w : X) :
    shift H z (0,Y) w = Chart.christoffel (H.P z.1).g z.2 Y w := by
  rw [shift]
  simp

/-- The derivative of a field of a plane energy on fixed section vectors. -/
theorem cov_const {r : ℕ} {F : SlabField 0 r} (hF : Smooth s F) (hz : z ∈ Planar.strip s)
    (V : Cylinder.Base) (w : Fin r → X) : form (H.cov F V z) w =
      fderivWithin ℝ (fun y => form (F y) w) (Planar.strip s) z V -
        ∑ i, form (F z) (update w i (shift H z V (w i))) := by
  have h := cov_form (H := H) hF hz V (Y := fun k _ => w k) fun _ => differentiableWithinAt_const _
  have hv (i : Fin r) : vectorCov H (fun _ => w i) z V = shift H z V (w i) := by
    rw [vectorCov,fderivWithin_const_apply,zero_apply,zero_add]
  simp only [hv] at h
  exact h

end Constant

namespace Charts

open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open DivCurl (arrayNorm)
open Heat.Plane (X)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Projection
open Sharp.Frame (SlabField Smooth)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {t : ℝ} (ht : t ∈ Icc 0 s)

local notation "𝓐" => C.cylinder v hs
local notation "𝓗" => C.plane v hs
local notation "D" => domain s

/-! ## The frames -/

theorem slice_frame (i : Fin 3) (x : X) :
    (C.sliceFrame v hs ht).frame i x = C.screenTriple v hs (t,x) i := rfl

set_option maxRecDepth 4000 in
theorem section_frame (i : Fin 2) (x : X) :
    (C.sectionFrame v hs ht).frame i x = (𝓐).axes (t,x) i := rfl

theorem ambient_frame (i : Fin 3) (x : X) :
    (C.ambientFrame v hs ht).frame i x = (𝓐).frame (t,x) i := rfl

/-! ## The fibre lengths -/

/-- The length of a restricted slice tensor. -/
theorem slice_length {r : ℕ} (T : X → ChartSpace [×r]→L[ℝ] ℝ) (x : X) :
    ‖(C.sliceFrame v hs ht).entries T x‖ = size (slotFrame B (C.faceIn v (t,x))) (T x) := by
  rw [← C.triple_size v hs (cut_mem ht x),EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

/-- The length of a covector of the cut. -/
theorem section_length {r : ℕ} (F : SlabField 0 r) (x : X) :
    ‖(C.sectionFrame v hs ht).entries (fun y => form (F (t,y))) x‖ = (𝓗).length F (t,x) := by
  have h (I : Fin r → Fin 2) : (C.sectionFrame v hs ht).entries (fun y => form (F (t,y))) x I =
      form (F (t,x)) ((𝓐).axes (t,x) ∘ I) :=
    congrArg (form (F (t,x))) (funext fun k => C.section_frame v hs ht (I k) x)
  have hn : (𝓗).length F (t,x) =
      arrayNorm fun I : Fin r → Fin 2 => form (F (t,x)) ((𝓐).axes (t,x) ∘ I) :=
    norm_array (H := 𝓗) (C.plane_axes v hs (cut_mem ht x)) (F (t,x))
  rw [EuclideanSpace.norm_eq,hn,arrayNorm]
  simp only [h,Real.norm_eq_abs,sq_abs]

/-- The square length of a cylinder form is the sum of the square lengths of its values. -/
theorem form_length (T : X → Base →L[ℝ] ChartSpace) (x : X) :
    ‖(C.ambientFrame v hs ht).mapEntries (C.sliceFrame v hs ht) T x‖ ^ 2 =
      ∑ i, B.g (C.faceIn v (t,x)) (T x ((𝓐).frame (t,x) i)) (T x ((𝓐).frame (t,x) i)) := by
  have hz := cut_mem ht x
  have hsym := (face_splitting C v hs hz).symm _ hz
  have h (Y : ChartSpace) := (C.screenTriple_ortho v hs hz).square (by simp) hsym Y
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,h]
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· ^ 2) (hsym _ _)

/-! ## Derivatives along a cut -/

include hs ht in
theorem cut_direction (x w : X) : fderivWithin ℝ (fun y : X => C.faceIn v (t,y)) univ x w =
    fderivWithin ℝ (C.faceIn v) D (t,x) (0,w) := by
  rw [fderivWithin_univ]
  exact cut_deriv ht (((C.faceIn_on v hs) _ (cut_mem ht x)).differentiableWithinAt (by simp)) w

/-- The connection along the cut is the connection along the face. -/
theorem cut_vec {W : Base → ChartSpace} {x : X} (hW : DifferentiableWithinAt ℝ W D (t,x)) (w : X) :
    vec (C.sliceFrame v hs ht).form univ (fun y => W (t,y)) x w =
      vec (slice B.toFramed (C.faceIn v) D) D W (t,x) (0,w) := by
  have h : (C.sliceFrame v hs ht).form x w (W (t,x)) =
      slice B.toFramed (C.faceIn v) D (t,x) (0,w) (W (t,x)) := by
    change slice B.toFramed (fun y : X => C.faceIn v (t,y)) univ x w (W (t,x)) = _
    rw [slice_apply,slice_apply,C.cut_direction v hs ht]
  rw [vec,vec,h,fderivWithin_univ,cut_deriv ht hW]

/-- The projected derivative of the cylinder on sections of the slice vectors. -/
theorem nablaE_link {z : Base} (hz : z ∈ D) {W : Base → ChartSpace}
    (hW : DifferentiableWithinAt ℝ W D z) {F : (𝓐).Section}
    (hF : ∀ y ∈ D, dι (C.face v y) (F y) = (0,W y)) (Y : Base) :
    dι (C.face v z) ((𝓐).nablaE F z Y) =
      (0,vec (slice B.toFramed (C.faceIn v) D) D W z Y) := by
  have hF' : ∀ᶠ y in 𝓝[D] z, F y = FixedFace.pull B (C.face v y) (0,W y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← hF y hy,pull_dι]
  have hd : DifferentiableWithinAt ℝ (fun y => ((0:ℝ),W y)) D z :=
    (differentiableWithinAt_const _).prodMk hW
  have h := full_link C v hs hz hd Y
  have hw : fderivWithin ℝ (fun y => ((0:ℝ),W y)) D z Y = (0,fderivWithin ℝ W D z Y) :=
    DFunLike.congr_fun (((hasFDerivWithinAt_const (0:ℝ) z _).prodMk
      hW.hasFDerivWithinAt).fderivWithin (Charts.domain_unique hs z hz)) Y
  refine (congrArg (dι (C.face v z)) ((𝓐).nablaE_full hz F Y)).trans
    ((slice_projection C v hs _ _).trans (Prod.ext rfl ?_))
  change (dι (C.face v z) ((𝓐).full F z Y)).2 = _
  rw [(𝓐).full_congr hz hF',h,hw,vec,slice_apply]
  rfl

theorem spatialFrame_link {z : Base} (hz : z ∈ D) (i : Fin 3) :
    dι (C.face v z) ((𝓐).spatialFrame i z) = (0,C.screenTriple v hs z i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (congrArg (dι (C.face v z)) ((𝓐).identify_generator z)).trans (C.normal_face v hs hz)
  · exact (congrArg (dι (C.face v z)) ((𝓐).identify_screen z _)).trans (C.lift_face v hs hz _)

include hs in
theorem link_metric {z : Base} (hz : z ∈ D) {x y : TangentSpace model (C.face v z)}
    {x' y' : ChartSpace} (hx : dι (C.face v z) x = (0,x')) (hy : dι (C.face v z) y = (0,y')) :
    metric B (C.face v z) x y = B.g (C.faceIn v z) x' y' := by
  rw [metric_apply,hx,hy,C.incl_face v (times_mem hs hz)]
  simp [Lapse.Fields.metric_apply]

/-! ## The three gradients -/

set_option maxRecDepth 4000 in
/-- The gradient of a restricted slice tensor consists of the derivatives `∇^E` along the cut. -/
theorem slice_gradient {r : ℕ} {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ}
    (hR : ContDiffOn ℝ ∞ R (Lapse.slab S)) (x : X) (a : Fin 2) (I : Fin r → Fin 3) :
    (C.restricted v hs ht r).gradient
        ((C.sliceFrame v hs ht).entries fun y => R (C.faceIn v (t,y))) x a I =
      nablaE B.toFramed R (C.faceIn v (t,x)) (0,screenFrame C v hs (t,x) a)
        (C.screenTriple v hs (t,x) ∘ I) := by
  have hz := cut_mem ht x
  have hT : ContDiff ℝ ∞ fun y : X => R (C.faceIn v (t,y)) :=
    cut_smooth ht (hR.comp (C.faceIn_on v hs) (C.faceIn_maps v hs))
  refine ((C.sliceFrame v hs ht).covariant_gradient _ _ _ _ hT x a I).trans ?_
  have h := ten_along (B := B.toFramed) (φ := fun y : X => C.faceIn v (t,y)) (x := x)
    (R := R) ((hR _ (C.faceIn_maps v hs hz)).differentiableWithinAt (by simp))
    (fun y _ => C.faceIn_maps v hs (cut_mem ht y))
    ((cut_smooth ht (C.faceIn_on v hs)).differentiable (by simp) x).differentiableWithinAt
    uniqueDiffWithinAt_univ (mem_univ x) ((𝓐).axes (t,x) a)
  refine (DFunLike.congr_fun h _).trans ?_
  exact congrArg (fun Y => nablaE B.toFramed R (C.faceIn v (t,x)) Y (C.screenTriple v hs (t,x) ∘ I))
    ((C.cut_direction v hs ht x _).trans (C.faceIn_space v hs hz _))

/-- A smooth field of a plane energy as a smooth map into the multilinear forms. -/
theorem form_smooth {r : ℕ} {F : SlabField 0 r} (hF : Smooth s F) :
    ContDiffOn ℝ ∞ (fun z => form (F z)) D := by
  let E : (X [×r]→L[ℝ] ℝ) →ₗ[ℝ] (Fin r → Fin 2) → ℝ :=
    { toFun := fun f w => f (Sharp.Frame.basis ∘ w)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE : LinearMap.ker E = ⊥ := by
    refine LinearMap.ker_eq_bot.mpr fun f g h => ContinuousMultilinearMap.ext fun w => ?_
    exact DFunLike.congr_fun (Basis.ext_multilinear (fun _ : Fin r => Sharp.Frame.basis)
      (f := f.toMultilinearMap) (g := g.toMultilinearMap) fun w => congrFun h w) w
  obtain ⟨L,hL⟩ := E.exists_leftInverse_of_injective hE
  have he (z : Base) : form (F z) = L.toContinuousLinearMap (E (form (F z))) :=
    (LinearMap.congr_fun hL _).symm
  refine (L.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun w => smooth_iff.mp hF w)).congr fun z _ => he z

/-- The section connection in the frame of the cut. -/
theorem section_connection (x Y w : X) :
    (C.sectionFrame v hs ht).form x Y w = shift (𝓗) (t,x) (0,Y) w :=
  (shift_space (𝓗) (t,x) Y w).symm

/-- The derivative `∇^P` along a cut on fixed section vectors. -/
theorem section_ten {r : ℕ} {F : SlabField 0 r} (hF : Smooth s F) (x Y : X) (w : Fin r → X) :
    ten (C.sectionFrame v hs ht).form univ (fun y => form (F (t,y))) x Y w =
      form ((𝓗).cov F (0,Y) (t,x)) w := by
  have hz := cut_mem ht x
  have hf := form_smooth hF
  have hT : ContDiff ℝ ∞ fun y : X => form (F (t,y)) := cut_smooth ht hf
  have hd : ContDiffOn ℝ ∞ (fun y => form (F y) w) D :=
    Projection.eval_smooth hf fun _ => contDiffOn_const
  rw [(C.sectionFrame v hs ht).ten_const hT x Y w,cov_const (𝓗) hF hz (0,Y) w]
  refine congrArg₂ (· - ·)
    (cut_deriv ht (f := fun y => form (F y) w) ((hd _ hz).differentiableWithinAt (by simp)) Y)
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [C.section_connection v hs ht]

set_option maxRecDepth 4000 in
/-- The gradient of a covector of the cut consists of the derivatives `∇^P` along the cut. -/
theorem section_gradient {F : SlabField 0 1} (hF : Smooth s F) (x : X) (a : Fin 2)
    (I : Fin 1 → Fin 2) : (C.cotangent v hs ht).gradient
        ((C.sectionFrame v hs ht).entries fun y => form (F (t,y))) x a I =
      form ((𝓗).cov F (0,(𝓐).axes (t,x) a) (t,x)) ((𝓐).axes (t,x) ∘ I) := by
  have hT : ContDiff ℝ ∞ fun y : X => form (F (t,y)) := cut_smooth ht (form_smooth hF)
  refine ((C.sectionFrame v hs ht).covariant_gradient _ _ _ _ hT x a I).trans ?_
  exact C.section_ten v hs ht hF x _ _

end Charts
end Curvature.Optical.FixedFace
