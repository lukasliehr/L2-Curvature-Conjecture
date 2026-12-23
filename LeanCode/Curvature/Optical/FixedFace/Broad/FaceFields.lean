import Curvature.Optical.AngularGeometry.ScreenNorm
import Curvature.Optical.AngularGeometry.SlabRules
import Curvature.Optical.FixedFace.Broad.SignedPhase
import Curvature.Optical.FixedFace.Ordinary.Data

/-!
# Screen tensors of the increasing phase on a face

For `st:fd114-1:face` and `st:first-angular:broad-transfer:main`. At the angle of the fixed face
data a spacetime screen tensor restricts to a tensor field of the plane energy. Its induced norm,
the norm of its projected derivative along L and that of its section derivative are the lengths of
the restriction, of its derivative along L and of its gradient. Both projected connections obey the
same product rule on the projections of constant vectors.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere ChartPlane)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open Heat.Plane (X)
open PlaneEnergy (form)
open Projection

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} {r : ℕ}

/-- The components of a spacetime tensor on the tangent vectors of the slices. -/
def sliced (F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ) (p : ChartPoint) : ChartSpace [×r]→L[ℝ] ℝ :=
  (F p).compContinuousLinearMap fun _ => .inr ℝ ℝ ChartSpace

theorem sliced_apply (F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ) (p : ChartPoint)
    (w : Fin r → ChartSpace) : sliced F p w = F p fun i => (0,w i) := rfl

section Smooth

private theorem mem_region_self {z : ChartPoint} (hz : z ∈ Lapse.slab S) (x : ChartSpace) :
    z ∈ region B.times (chartAt ChartSpace x) := ⟨⟨hz.1,mem_univ _⟩,mem_univ _,mem_univ _⟩

/-- Smooth fields of the normal product are smooth on the slab. -/
theorem tensor_smooth {F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ} (hF : SmoothTensor B.times F) :
    ContDiffOn ℝ ∞ F (Lapse.slab S) := by
  refine ((hF (chartAt ChartSpace 0) (chart_mem_maximalAtlas _)).mono
    fun z hz => mem_region_self hz 0).congr fun z _ => ?_
  change F z = AngularGeometry.pull (NormalSlab.frame (preferred z) z).inverse (F z)
  rw [PositivePhase.frame_id,ContinuousLinearMap.inverse_id,PositivePhase.pull_id]

theorem function_smooth {f : ChartPoint → ℝ} (hf : SmoothFunction B.times ChartSpace f) :
    ContDiffOn ℝ ∞ f (Lapse.slab S) :=
  (hf (chartAt ChartSpace 0) (chart_mem_maximalAtlas _)).mono fun _ hz => mem_region_self hz 0

theorem sliced_smooth {F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ} (hF : SmoothTensor B.times F) :
    ContDiffOn ℝ ∞ (sliced F) (Lapse.slab S) :=
  ((ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    fun _ : Fin r => ContinuousLinearMap.inr ℝ ℝ ChartSpace).contDiff (n := ∞)).comp_contDiffOn
      (tensor_smooth hF)

end Smooth

namespace Charts.Opposite

variable {C : Charts B K} {P : SpherePhase B.product} {θ : Sphere} {p : ChartPoint}
    (hC : C.Opposite P θ)
include hC

/-- The screen projections of constant slice vectors are smooth screen fields. -/
theorem screen_const (w : ChartSpace) :
    P.ScreenVector θ (fun q => (0,orth (B.g q) (V B C.U q) w)) where
  smooth := smoothVector_of B (contDiffOn_const.prodMk (C.orth_smooth.clm_apply contDiffOn_const))
  screen q hq := by
    rw [hC.proj ⟨hq,mem_univ _⟩]
    exact Prod.ext rfl (C.orth_idem ⟨hq,mem_univ _⟩ w)

/-- The projected derivative of a screen tensor is `∇^P` of its slice components. -/
theorem DP_slice {F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ} (hF : P.ScreenTensor θ F)
    (hp : p ∈ Lapse.slab S) (W : ChartPoint) (w : Fin r → ChartSpace) :
    P.DP θ F p W (fun i => (0,w i)) = C.nablaP (sliced F) p W w := by
  let y (i : Fin r) (q : ChartPoint) : ChartSpace := orth (B.g q) (V B C.U q) (w i)
  let Y (i : Fin r) (q : ChartPoint) : ChartPoint := (0,y i q)
  have hy (i : Fin r) : DifferentiableWithinAt ℝ (y i) (Lapse.slab S) p :=
    ((C.orth_smooth.clm_apply contDiffOn_const) p hp).differentiableWithinAt (by simp)
  have h₁ := PositivePhase.DP_eval hF (Y := Y) (fun i => hC.screen_const (w i)) hp.1 (mem_univ θ) W
  have h₂ := C.nablaP_rule hp ((sliced_smooth hF.smooth p hp).differentiableWithinAt (by simp)) hy
    (fun i q hq => C.orth_screen hq (w i)) W
  have h₃ : P.DP θ F p W (fun i => (0,w i)) = P.DP θ F p W fun i => Y i p := by
    rw [PositivePhase.DP,AngularGeometry.pull_apply,AngularGeometry.pull_apply]
    refine congrArg _ (funext fun i => ?_)
    rw [hC.proj hp,hC.proj hp]
    exact Prod.ext rfl (C.orth_idem hp (w i)).symm
  have h₄ : C.nablaP (sliced F) p W w = C.nablaP (sliced F) p W fun i => y i p := by
    change _ = (nablaE B.toFramed _ p W) fun i => orth (B.g p) (V B C.U p) (y i p)
    exact congrArg (nablaE B.toFramed _ p W) (funext fun i => (C.orth_idem hp (w i)).symm)
  rw [h₃,h₄,h₁,← sub_eq_iff_eq_add.mpr h₂]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [sliced_apply]
  refine congrArg (F p) (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj
    rw [update_self,update_self,PositivePhase.DV,hC.proj hp,B.product_cov,vec_slice hp (hy j)]
    rfl
  · rw [update_of_ne hj,update_of_ne hj]

end Charts.Opposite

namespace Charts

variable (C : Charts B K) (P : SpherePhase B.product) (θ : Sphere)

/-- The slice tensor R gives the components of the spacetime tensor F on the screens. -/
def Slices (F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ) (R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ) :
    Prop := ∀ q ∈ Lapse.slab S, ∀ w : Fin r → ChartSpace,
  F q (fun i => (0,w i)) = R q fun i => orth (B.g q) (V B C.U q) (w i)

variable {C P θ} {F : ChartPoint → ChartPoint [×r]→L[ℝ] ℝ}
    {R : ChartPoint → ChartSpace [×r]→L[ℝ] ℝ} {p : ChartPoint}

theorem Slices.nablaP (h : C.Slices F R) (hp : p ∈ Lapse.slab S) (W : ChartPoint) :
    C.nablaP (sliced F) p W = C.nablaP R p W := by
  have he : EqOn (Projection.pull (fun y => orth (B.g y) (V B C.U y)) (sliced F))
      (Projection.pull (fun y => orth (B.g y) (V B C.U y)) R) (Lapse.slab S) := fun q hq =>
    ContinuousMultilinearMap.ext fun w => by
      rw [Projection.pull_apply,Projection.pull_apply,sliced_apply,h q hq]
      exact congrArg _ (funext fun i => C.orth_idem hq (w i))
  rw [Charts.nablaP,Charts.nablaP,nablaE,nablaE,ten_congr he hp]

variable (v : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 S) {z : Base} (hz : z ∈ domain s)

local notation "𝓗" => C.plane v hs

include hs hz

private theorem some_basis : ∃ e : Fin 2 → X, ∀ i j, ((𝓗).P z.1).g z.2 (e i) (e j) =
    if i = j then 1 else 0 := ⟨_,C.plane_axes v hs hz⟩

namespace Opposite

variable (hC : C.Opposite P θ)
include hC

/-- An orthonormal basis of a section gives an orthonormal pair of the screen plane. -/
theorem face_pair {e : Fin 2 → X}
    (he : ∀ i j, ((𝓗).P z.1).g z.2 (e i) (e j) = if i = j then 1 else 0) :
    P.ScreenPair (C.faceIn v z) θ fun i => (0,slope C v z (e i)) where
  mem i := by
    have hp := C.faceIn_maps v hs hz
    rw [P.plane_proj hp.1 (mem_univ θ),hC.proj hp]
    exact Prod.ext rfl (C.slope_orth v hs hz (e i))
  pair i j := by
    refine Eq.trans ?_ ((slope_metric C v hs hz (e i) (e j)).trans (he i j))
    change B.metric _ (0,_) (0,_) = _
    rw [Lapse.Fields.metric_apply,mul_zero,zero_add]

/-- The induced norm at a point of the face is the length of the restriction. -/
theorem size_face (h : C.Slices F R) :
    P.size (C.faceIn v z) θ (F (C.faceIn v z)) = (𝓗).length (C.faceField v R) z := by
  obtain ⟨e,he⟩ := some_basis (C := C) v hs hz
  rw [(hC.face_pair v hs hz he).size (C.faceIn_maps v hs hz).1 (mem_univ θ),
    C.length_face v hs he,frameLength_eq,DivCurl.arrayNorm]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => congrArg (· ^ 2) ?_)
  refine (h _ (C.faceIn_maps v hs hz) _).trans (congrArg _ (funext fun i => ?_))
  exact C.slope_orth v hs hz _

/-- The derivative along L of a screen tensor and of its restriction have the same length. -/
theorem size_DL (hF : P.ScreenTensor θ F) (hR : ContDiffOn ℝ ∞ R (Lapse.slab S))
    (h : C.Slices F R) :
    P.size (C.faceIn v z) θ (P.DP θ F (C.faceIn v z) (P.L (C.faceIn v z) θ)) =
      (𝓗).length ((𝓗).DL (C.faceField v R)) z := by
  obtain ⟨e,he⟩ := some_basis (C := C) v hs hz
  have hp := C.faceIn_maps v hs hz
  have h₀ : (𝓗).length ((𝓗).DL (C.faceField v R)) z = (𝓗).length
      (C.faceField v fun p => C.nablaP R p (FixedFace.L B C.U p)) z := by
    rw [PlaneEnergy.length,C.DL_face v hs hR hz]
    rfl
  rw [h₀,(hC.face_pair v hs hz he).size hp.1 (mem_univ θ),C.length_face v hs he,frameLength_eq,
    DivCurl.arrayNorm]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => congrArg (· ^ 2) ?_)
  rw [← hC.L hp,← h.nablaP hp]
  exact hC.DP_slice hF hp _ _

/-- The section derivative of a screen tensor has the length of the gradient of its restriction. -/
theorem size_nabla (hF : P.ScreenTensor θ F) (hR : ContDiffOn ℝ ∞ R (Lapse.slab S))
    (h : C.Slices F R) : P.size (C.faceIn v z) θ (P.nabla θ F (C.faceIn v z)) =
      (𝓗).length ((𝓗).gradient (C.faceField v R)) z := by
  obtain ⟨e,he⟩ := some_basis (C := C) v hs hz
  have hp := C.faceIn_maps v hs hz
  have hb := hC.face_pair v hs hz he
  rw [hb.size hp.1 (mem_univ θ),frameLength_eq,PlaneEnergy.length,norm_array he,
    DivCurl.arrayNorm]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => congrArg (· ^ 2) ?_)
  have h₀ := hb.fix hp.1 (mem_univ θ) (w 0)
  have h₁ := C.gradient_face v hs hR hz (e (w 0)) fun i => e (w i.succ)
  have h₂ : e ∘ w = Fin.cons (e (w 0)) fun i => e (w i.succ) := (Fin.cons_self_tail _).symm
  rw [PositivePhase.nabla_apply,h₂,h₁,← h.nablaP hp]
  exact (congrArg (P.DP θ F _ · _) h₀).trans (hC.DP_slice hF hp _ _)

end Opposite

/-- The length of a slab function on the face. -/
theorem length_scalar (f : ChartPoint → ℝ) :
    (𝓗).length (C.onFace v f) z = |f (C.faceIn v z)| := by
  obtain ⟨e,he⟩ := some_basis (C := C) v hs hz
  exact C.length_onFace v hs he f

end Charts

end Curvature.Optical.FixedFace
