import Curvature.Optical.Cylinder.Koszul
import Curvature.Optical.FixedFace.Cylinder
import Curvature.Optical.PlaneEnergy.Face
import Curvature.Optical.PlaneEnergy.Slots

/-!
# The section metrics and the time connection of a fixed face

For `st:fm109-2:fixed-face-data`. In the coordinates of the face the section metric is the
restriction of `Φ_t^*g(t)` to `{v} × ℝ²`, so it lies between `K⁻¹e` and `Ke`. The projected
connection along `∂_t` is `∂_t + nχ^♯`, which is compatible with the section metrics since
`∂_tγ_t = 2nχ`. This is the plane energy of the face, with measure `dν_H = n dt dA_t`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase (Product)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ} {z : Base}

theorem V_smooth : Slab.Smooth (Icc 0 S) (V B C.U) := by
  obtain ⟨θ,hθ⟩ := NormedSpace.sphere_nonempty (E := ChartSpace) (x := 0) |>.mpr zero_le_one
  have h := C.phase.smooth_V_ext ⟨θ,hθ⟩
  rwa [funext (C.V_eq ⟨θ,hθ⟩)] at h

theorem L_smooth : Slab.Smooth (Icc 0 S) (L B C.U) :=
  NormalizedPhase.smooth_postcomp (a := fun p : ChartPoint × ChartSpace => p.1 + (0,p.2))
    (NormalizedPhase.smooth_pair (smooth_T B) C.V_smooth) isOpen_univ (fun _ _ => mem_univ _)
    (contDiff_fst.add (contDiff_const.prodMk contDiff_snd)).contDiffOn

/-- The differential of the section chart `y ↦ Φ_t(v,y)`, as a slice vector. -/
def tangent (z : Base) : X →L[ℝ] ChartPoint :=
  (ContinuousLinearMap.inr ℝ ℝ ChartSpace).comp
    ((fderiv ℝ (C.Φ z.1) (v,z.2)).comp (ContinuousLinearMap.inr ℝ ℝ X))

theorem tangent_apply (z : Base) (w : X) :
    C.tangent v z w = (0,fderiv ℝ (C.Φ z.1) (v,z.2) (0,w)) := rfl

/-- The restriction of a bilinear form of the slab to the tangent vectors of the section. -/
def screenForm (Q : ChartPoint → Form ChartPoint) (z : Base) : Form X :=
  pullForm (C.tangent v z) (Q (C.faceIn v z))

theorem screenForm_apply (Q : ChartPoint → Form ChartPoint) (z : Base) (w w' : X) :
    C.screenForm v Q z w w' = Q (C.faceIn v z) (C.tangent v z w) (C.tangent v z w') := rfl

/-- The section metric `γ_t`. -/
def gamma : Base → Form X := C.screenForm v B.metric

/-- The null second form `χ(X,Y) = g(D_X L,Y)` on the section. -/
def chi : Base → Form X := C.screenForm v fun p => (B.metric p).comp (B.derivative (L B C.U) p)

theorem gamma_apply (z : Base) (w w' : X) : C.gamma v z w w' =
    B.g (C.faceIn v z) (fderiv ℝ (C.Φ z.1) (v,z.2) (0,w)) (fderiv ℝ (C.Φ z.1) (v,z.2) (0,w')) :=
  slice_metric _ _ _

theorem gamma_symm (hz : z.1 ∈ Icc 0 S) (w w' : X) : C.gamma v z w w' = C.gamma v z w' w :=
  B.metric_symm (C.faceIn_mem v hz) _ _

theorem gamma_bounds (hz : z.1 ∈ Icc 0 S) (w : X) :
    K⁻¹ * ‖w‖^2 ≤ C.gamma v z w w ∧ C.gamma v z w w ≤ K * ‖w‖^2 := by
  have h := C.comparable z.1 hz (v,z.2) (0,w)
  simp only [zero_pow two_ne_zero,zero_add] at h
  rw [gamma_apply]
  exact h

variable (hs : s ∈ Ioc 0 S)
include hs

theorem tangent_smooth : ContDiffOn ℝ ∞ (C.tangent v) (domain s) := by
  have hd := (C.faceIn_on v hs).fderivWithin (m := ∞) (domain_unique hs) (by simp)
  refine (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ X))).congr
    fun z hz => ?_
  exact ContinuousLinearMap.ext fun w => (C.faceIn_space v hs hz w).symm

theorem faceIn_maps : MapsTo (C.faceIn v) (domain s) (Lapse.slab S) := fun _ hz =>
  C.faceIn_mem v (times_mem hs hz)

theorem screenForm_smooth {Q : ChartPoint → Form ChartPoint}
    (hQ : ContDiffOn ℝ ∞ Q (Lapse.slab S)) :
    ContDiffOn ℝ ∞ (C.screenForm v Q) (domain s) := by
  have hd := C.tangent_smooth v hs
  exact ((ContinuousLinearMap.compL ℝ X ChartPoint ℝ).flip.contDiff.comp_contDiffOn hd).clm_comp
    ((hQ.comp (C.faceIn_on v hs) (C.faceIn_maps v hs)).clm_comp hd)

theorem gamma_smooth : ContDiffOn ℝ ∞ (C.gamma v) (domain s) :=
  C.screenForm_smooth v hs B.metric_smooth

theorem chi_smooth : ContDiffOn ℝ ∞ (C.chi v) (domain s) :=
  C.screenForm_smooth v hs (B.metric_smooth.clm_comp (B.derivative_smooth C.L_smooth.smooth))

theorem cylinder_lift (hz : z ∈ domain s) (w : X) :
    dι (C.face v z) ((C.cylinder v hs).lift z w) = C.tangent v z w :=
  (C.face_deriv v hs hz (0,w)).trans (C.faceIn_space v hs hz w)

theorem cylinder_γ (hz : z ∈ domain s) : (C.cylinder v hs).γ z = C.gamma v z := by
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun w' => ?_
  refine (metric_apply B (C.face v z) _ _).trans ?_
  refine (congrArg₂ (fun a b => B.metric (incl (C.face v z)) a b) (C.cylinder_lift v hs hz w)
    (C.cylinder_lift v hs hz w')).trans ?_
  rw [C.incl_face v (times_mem hs hz)]
  rfl

theorem cylinder_n (hz : z ∈ domain s) : (C.cylinder v hs).n z = B.n (C.faceIn v z) := by
  refine (lapse_eq B (C.face v z)).trans ?_
  rw [C.incl_face v (times_mem hs hz)]

theorem cylinder_χ (hz : z ∈ domain s) (w w' : X) :
    (C.cylinder v hs).χ z w w' = C.chi v z w w' := by
  refine (metric_apply B (C.face v z) _ _).trans ?_
  have h := connection B C.L_smooth C.L_cylinder (C.face v z) ((C.cylinder v hs).lift z w)
  refine (congrArg₂ (fun a b => B.metric (incl (C.face v z)) a b) h
    (C.cylinder_lift v hs hz w')).trans ?_
  rw [C.cylinder_lift v hs hz,C.incl_face v (times_mem hs hz)]
  rfl

theorem chi_symm (hz : z ∈ domain s) (w w' : X) : C.chi v z w w' = C.chi v z w' w := by
  rw [← C.cylinder_χ v hs hz,← C.cylinder_χ v hs hz]
  exact (C.cylinder v hs).χ_symm hz w w'

/-- The time derivative of the section metrics is `2nχ`. -/
theorem gamma_time (hz : z ∈ domain s) (w w' : X) :
    fderivWithin ℝ (C.gamma v) (domain s) z (1,0) w w' =
      2 * B.n (C.faceIn v z) * C.chi v z w w' := by
  have h := (C.cylinder v hs).γ_time hz w w'
  rwa [fderivWithin_congr (fun y hy => C.cylinder_γ v hs hy) (C.cylinder_γ v hs hz),
    C.cylinder_n v hs hz,C.cylinder_χ v hs hz] at h

omit hs in
theorem gamma_invertible (hz : z.1 ∈ Icc 0 S) : (C.gamma v z).IsInvertible := by
  refine Chart.Form.invertible_of_injective fun w w' h => ?_
  by_contra hn
  have hp := (C.gamma_bounds v hz (w-w')).1
  have h0 : C.gamma v z (w-w') = 0 := by rw [map_sub,h,sub_self]
  have hK : 0 < K⁻¹ * ‖w-w'‖^2 := mul_pos (inv_pos.mpr (zero_lt_one.trans_le C.one_le))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)
  rw [h0,zero_apply] at hp
  exact absurd hK hp.not_gt

/-- The endomorphism `nχ^♯` of the projected connection along `∂_t`. -/
def drift (z : Base) : X →L[ℝ] X :=
  (C.gamma v z).inverse.comp (B.n (C.faceIn v z) • C.chi v z)

omit hs in
theorem drift_pair (hz : z.1 ∈ Icc 0 S) (w w' : X) : C.gamma v z (C.drift v z w) w' =
    B.n (C.faceIn v z) * C.chi v z w w' :=
  DFunLike.congr_fun ((C.gamma_invertible v hz).self_apply_inverse
    ((B.n (C.faceIn v z) • C.chi v z) w)) w'

theorem drift_smooth : ContDiffOn ℝ ∞ (C.drift v) (domain s) := by
  have hi : ContDiffOn ℝ ∞ (fun z => (C.gamma v z).inverse) (domain s) := fun z hz =>
    ((C.gamma_invertible v (times_mem hs hz)).contDiffAt_map_inverse).comp_contDiffWithinAt z
      (C.gamma_smooth v hs z hz)
  exact hi.clm_comp ((B.lapse_smooth.comp (C.faceIn_on v hs) (C.faceIn_maps v hs)).smul
    (C.chi_smooth v hs))

/-- The section metrics over all times, constant outside `[0,s]`. -/
def sections (r : ℝ) : Heat.Plane.Comparable K where
  one_le := C.one_le
  g y := C.gamma v ((projIcc 0 s hs.1.le r).val,y)
  smooth := by
    have h := (C.gamma_smooth v hs).comp (s := univ)
      (contDiff_const (c := (projIcc 0 s hs.1.le r).val) |>.prodMk contDiff_id).contDiffOn
      fun y _ => ⟨(projIcc 0 s hs.1.le r).property,mem_univ _⟩
    exact contDiffOn_univ.mp h
  symm y := C.gamma_symm v (z := ((projIcc 0 s hs.1.le r).val,y))
    ⟨(projIcc 0 s hs.1.le r).property.1,(projIcc 0 s hs.1.le r).property.2.trans hs.2⟩
  bounds y := C.gamma_bounds v (z := ((projIcc 0 s hs.1.le r).val,y))
    ⟨(projIcc 0 s hs.1.le r).property.1,(projIcc 0 s hs.1.le r).property.2.trans hs.2⟩

theorem sections_eq {r : ℝ} (hr : r ∈ Icc 0 s) (y : X) :
    (C.sections v hs r).g y = C.gamma v (r,y) := by
  change C.gamma v ((projIcc 0 s hs.1.le r).val,y) = _
  rw [projIcc_of_mem hs.1.le hr]

/-- The section metrics, the lapse and the projected connection of the face over `[0,s]`. -/
def plane : PlaneEnergy K s where
  time := ⟨hs.1,hs.2.trans B.time.2⟩
  P := C.sections v hs
  metric := (C.gamma_smooth v hs).congr fun z hz => C.sections_eq v hs hz.1 z.2
  n z := B.n (C.faceIn v z)
  smooth := B.lapse_smooth.comp (C.faceIn_on v hs) (C.faceIn_maps v hs)
  lapse z hz := B.lapse _ (C.faceIn_maps v hs hz)
  A := C.drift v
  connection := C.drift_smooth v hs
  compatible t ht x w w' := by
    have hz : ((t,x) : Base) ∈ domain s := ⟨ht,mem_univ _⟩
    have hm : MapsTo (fun r : ℝ => ((r,x) : Base)) (Icc 0 s) (domain s) := fun r hr =>
      mk_mem_prod hr (mem_univ _)
    have hd := (((C.gamma_smooth v hs) _ hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h := hd.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ _)) hm
    have h' : HasDerivWithinAt (fun r => C.gamma v (r,x) w w')
        (fderivWithin ℝ (C.gamma v) (domain s) (t,x) (1,0) w w') (Icc 0 s) t :=
      (h.clm_apply (hasDerivWithinAt_const _ _ w)).clm_apply
        (hasDerivWithinAt_const _ _ w') |>.congr_deriv (by simp)
    refine (h'.congr (fun r hr => by rw [C.sections_eq v hs hr])
      (by rw [C.sections_eq v hs ht])).congr_deriv ?_
    have ht' := times_mem hs hz
    rw [C.gamma_time v hs hz,C.sections_eq v hs ht,C.drift_pair v ht',
      C.gamma_symm v ht' w,C.drift_pair v ht',C.chi_symm v hs hz w' w]
    ring

end Curvature.Optical.FixedFace.Charts
