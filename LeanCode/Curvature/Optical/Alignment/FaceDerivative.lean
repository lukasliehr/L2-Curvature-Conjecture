import Curvature.Optical.Alignment.FaceFrame
import Curvature.Optical.Buffer.Angular.TraceSplit

/-!
# Derivatives of screen tensors along a face

For Lemmas `st:fd115-3:normal-coefficients`, `st:fd115-3:shear-equation` and `st:fd115-3:shear`.
The components of a screen tensor F in the parallel frame have the components of `n D_L F` as their
time derivative. On a section the covariant derivative of the restriction of F for the metric of the
leaf is the restriction of the section derivative `∇̸F`.
-/

open Filter Module Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment.FaceSetting

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Function (update)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Sharp.Frame (Regular Smooth Word basis components components_append words)
open Slab (side)
open Strategy.Provisional
open Transported (Along.cov)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {z : ℝ × R₂}
  {C : FaceChart T σ θ} {c K : ℝ} (Q : FaceSetting C c K) {r : ℕ} {F : SlotField r}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)
local notation "𝓨" => side (Icc (0:ℝ) S) Space

/-- The components of a covariant field in the parallel frame of the screen. -/
def frameComp (F : SlotField r) (z : ℝ × R₂) (w : Fin r → Fin 2) : ℝ :=
  F (C.face c z) fun i => Q.screen z (w i)

theorem screenPair (hz : z ∈ 𝓧) : (T.phase σ).ScreenPair (C.face c z) θ (Q.screen z) :=
  ⟨fun i => Q.screen_plane hz.1 i,(Q.screen_frame hz.1).ortho⟩

theorem screen_smooth (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => Q.screen y i) 𝓧 :=
  (lift_smooth C c).clm_apply (Q.A.smooth i)

theorem face_comp_smooth (C : FaceChart T σ θ) (c : ℝ) (hF : ContDiffOn ℝ ∞ F 𝓨) :
    ContDiffOn ℝ ∞ (fun y => F (C.face c y)) 𝓧 :=
  hF.comp (face_smooth C c) fun _ hy => ⟨hy.1,mem_univ _⟩

theorem frameComp_smooth (hF : ContDiffOn ℝ ∞ F 𝓨) (w : Fin r → Fin 2) :
    ContDiffOn ℝ ∞ (fun y => Q.frameComp F y w) 𝓧 :=
  FixedFace.Projection.eval_smooth (face_comp_smooth C c hF) fun i => Q.screen_smooth (w i)

/-- The restriction of a smooth covariant field to a face is smooth. -/
theorem planeField_smooth (C : FaceChart T σ θ) (c : ℝ) (hF : ContDiffOn ℝ ∞ F 𝓨) :
    Smooth S (C.planeField c F) := fun I J =>
  (FixedFace.Projection.eval_smooth (face_comp_smooth C c hF)
    fun a => (lift_smooth C c).clm_apply (contDiffOn_const (c := basis (J a)))).congr
      fun z _ => C.planeField_components c F z I J

theorem tensor_smooth (hF : (T.phase σ).ScreenTensor θ F) : ContDiffOn ℝ ∞ F 𝓨 :=
  Buffer.tensor_contDiff hF.smooth

/-- A screen tensor sees the components of its arguments in the frame. -/
theorem slot_screen (hz : z ∈ 𝓧) (hF : (T.phase σ).ScreenTensor θ F) (w : Fin r → Fin 2)
    (i : Fin r) (Y : Event) :
    F (C.face c z) (update (fun i => Q.screen z (w i)) i Y) =
      ∑ k, T.slab.metric (C.face c z) Y (Q.screen z k) * Q.frameComp F z (update w i k) := by
  have hs := Q.screenPair hz
  have hp : (C.face c z).1 ∈ Icc 0 S := hz.1
  have he : (fun j => (T.phase σ).proj (C.face c z) θ (update (fun i => Q.screen z (w i)) i Y j)) =
      update (fun i => Q.screen z (w i)) i ((T.phase σ).proj (C.face c z) θ Y) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp only [ne_eq,hj,not_false_eq_true,Function.update_of_ne]
      exact hs.fix hp (mem_univ θ) (w j)
  rw [← hF.screen (C.face c z) hp,pull_apply,he,hs.proj hp (mem_univ θ)]
  refine ((F (C.face c z)).toMultilinearMap.map_update_sum Finset.univ i _ _).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  change F (C.face c z) (update _ i (_ • Q.screen z k)) = _
  rw [ContinuousMultilinearMap.map_update_smul,smul_eq_mul]
  refine congrArg (_ * ·) (congrArg (F (C.face c z)) (funext fun j => ?_))
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
  · simp only [ne_eq,hj,not_false_eq_true,Function.update_of_ne]

/-- The derivative of the components in the parallel frame. -/
theorem frameComp_deriv (hz : z ∈ 𝓧) (hF : (T.phase σ).ScreenTensor θ F) (V : ℝ × R₂)
    (w : Fin r → Fin 2) :
    fderivWithin ℝ (fun y => Q.frameComp F y w) 𝓧 z V =
      (T.phase σ).DP θ F (C.face c z) (fderivWithin ℝ (C.face c) 𝓧 z V)
        (fun i => Q.screen z (w i)) +
        ∑ i, ∑ k, Q.faceConn z V (w i) k * Q.frameComp F z (update w i k) := by
  have hA := face_along C c hz
  have hs := Q.screenPair hz
  have hp : (C.face c z).1 ∈ Icc 0 S := hz.1
  have h₁ : HasFDerivWithinAt (fun y => F (C.face c y)) ((fderivWithin ℝ F 𝓨
      (C.face c z)).comp (fderivWithin ℝ (C.face c) 𝓧 z)) 𝓧 z :=
    ((tensor_smooth hF (C.face c z) ⟨hz.1,mem_univ _⟩).differentiableWithinAt
      (by simp)).hasFDerivWithinAt.comp z hA.df.hasFDerivWithinAt fun y hy => ⟨hy.1,mem_univ _⟩
  have h₂ (i : Fin r) := ((Q.screen_smooth (w i) z hz).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have h := (h₁.continuousMultilinearMap_apply h₂).fderivWithin (hA.src z hz)
  have hd : (T.phase σ).DP θ F (C.face c z) (fderivWithin ℝ (C.face c) 𝓧 z V)
      (fun i => Q.screen z (w i)) = T.slab.covT (C.face c z) F
        (fderivWithin ℝ (C.face c) 𝓧 z V) (fun i => Q.screen z (w i)) := by
    rw [PositivePhase.DP,pull_apply,T.slab.covT_congr hF.screen hp]
    exact congrArg _ (funext fun i => hs.fix hp (mem_univ θ) (w i))
  have hc (i : Fin r) : ∑ k, Q.faceConn z V (w i) k * Q.frameComp F z (update w i k) =
      F (C.face c z) (update (fun i => Q.screen z (w i)) i (Along.cov 𝓧 (C.face c) (slabConn T) V
        (fun y => Q.screen y (w i)) z)) := (Q.slot_screen hz hF w i _).symm
  change fderivWithin ℝ (fun y => F (C.face c y) fun i => Q.screen y (w i)) _ z V = _
  rw [h,hd,MassiveShear.covT_space]
  simp only [hc,Along.cov,ContinuousMultilinearMap.map_update_add,Finset.sum_add_distrib]
  simp only [add_apply,ContinuousLinearMap.comp_apply,_root_.sum_apply,
    ContinuousMultilinearMap.apply_apply,ContinuousMultilinearMap.toContinuousLinearMap_apply]
  change _ = _ - ∑ i, F (C.face c z) (update (fun i => Q.screen z (w i)) i (slabConn T (C.face c z)
    (fderivWithin ℝ (C.face c) 𝓧 z V) (Q.screen z (w i)))) + (_ + _)
  have hf (a b c : ℝ) : a + b = a - c + (b + c) := by ring
  exact hf _ _ _

/-- The time derivative of the restriction of a screen tensor to a face. -/
theorem Dt_planeField (hF : (T.phase σ).ScreenTensor θ F) (hz : z ∈ 𝓧) :
    Q.A.Dt (C.planeField c F) z = C.planeField c (fun p => T.slab.n p •
      (T.phase σ).DP θ F p ((T.phase σ).L p θ)) z := by
  obtain ⟨t,y⟩ := z
  have ht : t ∈ Icc 0 S := hz.1
  refine (components (Q.A.e t y) 0 r).injective (PiLp.ext fun w => ?_)
  have hs := Q.A.components_time (planeField_smooth C c (tensor_smooth hF)) ht y
  have h₁ : HasDerivWithinAt (fun s => Q.A.entries (C.planeField c F) (s,y) w)
      (Q.A.entries (Q.A.Dt (C.planeField c F)) (t,y) w) (Icc 0 S) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) w).hasFDerivAt.comp_hasDerivWithinAt t hs
  have hl : HasDerivWithinAt (fun r : ℝ => ((r,y) : ℝ × R₂)) (1,0) (Icc 0 S) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ y)
  let J := ((words 0 r).symm w).2
  have h₂ := ((Q.frameComp_smooth (tensor_smooth hF) J (t,y) hz).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t hl (time_line y)
  have h₃ : HasDerivWithinAt (fun s => Q.A.entries (C.planeField c F) (s,y) w)
      (fderivWithin ℝ (fun y => Q.frameComp F y J) 𝓧 (t,y) (1,0)) (Icc 0 S) t :=
    h₂.congr (fun s _ => Q.entries_apply F (s,y) w) (Q.entries_apply F (t,y) w)
  refine ((uniqueDiffOn_Icc T.pos t ht).eq_deriv _ h₁ h₃).trans ?_
  rw [Q.frameComp_deriv hz hF,face_tangent_time C c hz]
  simp only [Q.faceConn_time hz,zero_mul,Finset.sum_const_zero,add_zero]
  refine Eq.trans ?_ (Q.entries_apply (fun p => T.slab.n p •
    (T.phase σ).DP θ F p ((T.phase σ).L p θ)) (t,y) w).symm
  rw [PositivePhase.DP,map_smul]
  rfl

/-- The derivatives along a section of the restriction of a screen tensor. -/
theorem spatial_planeField (hF : (T.phase σ).ScreenTensor θ F) {t : ℝ} (ht : t ∈ Icc 0 S)
    (y v : R₂) (I : Word 0) (J : Word r) : components (Q.A.e t y) 0 r
      (Sharp.Frame.spatial (Q.A.P t) (fun x => C.planeField c F (t,x)) y v) (Fin.append I J) =
        (T.phase σ).DP θ F (C.face c (t,y)) (FaceSetting.lift C c (t,y) v)
          fun a => Q.screen (t,y) (J a) := by
  have hz : (t,y) ∈ 𝓧 := ⟨ht,mem_univ _⟩
  let L := Q.A.leaf t ht
  have hR : Regular fun x => C.planeField c F (t,x) :=
    (planeField_smooth C c (tensor_smooth hF)).slice ht
  have h := L.component_identity hR y v (Fin.append I J)
  have hl (x : R₂) (J : Word r) : L.list (fun x => C.planeField c F (t,x)) x (Fin.append I J) =
      Q.frameComp F (t,x) J := by
    refine (Q.entries_apply F (t,x) (Fin.append I J)).trans ?_
    have hw : (words 0 r).symm (Fin.append I J) = (I,J) := (words 0 r).symm_apply_apply (I,J)
    rw [hw]
    rfl
  have hd : fderiv ℝ (L.list fun x => C.planeField c F (t,x)) y v (Fin.append I J) =
      fderivWithin ℝ (fun y => Q.frameComp F y J) 𝓧 (t,y) (0,v) := by
    have h₁ : DifferentiableAt ℝ (L.list fun x => C.planeField c F (t,x)) y :=
      ((L.smooth_iff _).mp hR).differentiable (by simp) y
    have h₂ := (EuclideanSpace.proj (𝕜 := ℝ) (Fin.append I J : Word (0+r))).hasFDerivAt.comp y
      h₁.hasFDerivAt
    have h₃ := (MassiveShear.Face.fderiv_section (S := S) ht
      ((Q.frameComp_smooth (tensor_smooth hF) J (t,y) hz).differentiableWithinAt (by simp)) v)
    refine Eq.trans ?_ h₃.2.symm
    have h₄ : fderiv ℝ (fun x => Q.frameComp F (t,x) J) y = _ :=
      (h₂.congr_of_eventuallyEq (Eventually.of_forall fun x => (hl x J).symm)).fderiv
    rw [h₄]
    rfl
  rw [hd,Q.frameComp_deriv hz hF,face_tangent_space C c hz,Fin.sum_univ_add] at h
  simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_add,Fin.append_right,
    Sharp.Frame.Spatial.update_right,hl,Q.faceConn_space ht] at h
  exact (add_right_cancel h).symm

/-- On a section the leaf derivative of the restriction is the restriction of `∇̸F`. -/
theorem gradient_planeField (hF : (T.phase σ).ScreenTensor θ F) {t : ℝ} (ht : t ∈ Icc 0 S)
    (y : R₂) : Sharp.Frame.spatialGradient (Q.A.P t) (fun x => C.planeField c F (t,x)) y =
      C.planeField c ((T.phase σ).nabla θ F) (t,y) := by
  have hz : (t,y) ∈ 𝓧 := ⟨ht,mem_univ _⟩
  refine (components (Q.A.e t y) 0 (r+1)).injective (PiLp.ext fun w => ?_)
  obtain ⟨⟨I,J⟩,rfl⟩ := (words 0 (r+1)).surjective w
  obtain ⟨a,J,rfl⟩ : ∃ a J', J = Fin.cons a J' := ⟨J 0,Fin.tail J,(Fin.cons_self_tail J).symm⟩
  have hw : (words 0 (r+1)).symm (words 0 (r+1) (I,Fin.cons a J)) = (I,Fin.cons a J) :=
    (words 0 (r+1)).symm_apply_apply _
  have h₁ := Q.entries_apply ((T.phase σ).nabla θ F) (t,y) (words 0 (r+1) (I,Fin.cons a J))
  rw [hw] at h₁
  refine Eq.trans ?_ h₁.symm
  rw [PositivePhase.nabla_apply]
  change components (Q.A.e t y) 0 (r+1) _ (Fin.append I (Fin.cons a J)) = _
  rw [components_append,← Tensor.insert_basis,Sharp.Frame.spatial_insert,← components_append,
    Q.spatial_planeField hF ht y _ I J]
  have hp := (Q.screenPair hz).fix (p := C.face c (t,y)) hz.1 (mem_univ θ) a
  change _ = (T.phase σ).DP θ F (C.face c (t,y)) ((T.phase σ).proj (C.face c (t,y)) θ
    (Q.screen (t,y) a)) _
  rw [hp]
  rfl

end Curvature.Optical.Alignment.FaceSetting
