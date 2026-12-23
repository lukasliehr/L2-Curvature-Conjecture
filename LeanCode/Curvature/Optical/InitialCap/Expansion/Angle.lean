import Curvature.Optical.InitialCap.Expansion.Identities

/-!
# Angular derivatives of the cap fields

For step 1 of Lemma `st:fd096-3:expansion`. The angular derivatives of the null form and of the
torsion on tangent vectors, and the covariant derivative of the angular derivative of the normal,
expressed by the angular derivative of the leaf form, the tangential derivative of the angular
derivative of the lapse, and products of first derivatives.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

local notation "𝒜" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

/-- Forms are smooth when their entries are. -/
theorem form_at {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → Chart.Form Ambient} {p : V}
    (h : ∀ j k, ContDiffAt ℝ ∞ (fun q => f q (axis j) (axis k)) p) : ContDiffAt ℝ ∞ f p := by
  have hm : ContDiffAt ℝ ∞ (fun q => ∑ j : Fin 3, ∑ k : Fin 3, f q (axis j) (axis k) •
      matrixForm 3 (Matrix.single j k 1)) p :=
    ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => (h j k).smul contDiffAt_const
  refine hm.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  have he : f q = matrixForm 3 (Matrix.of fun j k => f q (axis j) (axis k)) := by
    change f q = RicciCoordinates.form _
    ext v z
    conv_lhs => rw [← Sobolev.sum_coord_axis v,← Sobolev.sum_coord_axis z]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
      RicciCoordinates.form_apply,Matrix.of_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [he,Matrix.matrix_eq_sum_single (Matrix.of fun j k => f q (axis j) (axis k))]
  simp only [map_sum,Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

variable (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere) (x : Ambient)

section Pointwise
include r

theorem theta_joint :
    ContMDiff 𝒜 𝓘(ℝ,Chart.Form Ambient) ∞ (fun z : Ambient × Sphere => C.theta z.2 z.1) :=
  joint (J := C.theta) fun w x => form_at fun j k =>
    (SelectedCartesian.radial_theta r w x (axis j) (axis k)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ =>
        congrArg (fun T : Chart.Form Ambient => T (axis j) (axis k)) (bridge_theta C r _ _))

theorem logb_joint : ContMDiff 𝒜 𝓘(ℝ,ℝ) ∞
    (fun z : Ambient × Sphere => (fun (q : Sphere) (y : Ambient) => Real.log (C.b q y)) z.2 z.1) :=
  fun z => ((Real.contDiffAt_log.mpr (b_pos C r z.2 z.1).ne').contMDiffAt).comp z
    ((bridge_smooth C r).1 z)

theorem DN_fixed : ContMDiffAt (𝓡 2) 𝓘(ℝ,Ambient →L[ℝ] Ambient) ∞ (fun q => C.DN q x) w :=
  smooth_add
    (fixed_smooth (J := fun z y => fderiv ℝ (C.N z) y) (joint_fderiv (N_joint C r)) x w)
    (smooth_map ((C.phys w).Γ x).flip (fixed_smooth (N_joint C r) x w))

theorem delta_DN (e : planeAt w) : delta C.DN w x e = C.DW w x e := by
  have h := (angle_add
    (fixed_smooth (J := fun z y => fderiv ℝ (C.N z) y) (joint_fderiv (N_joint C r)) x w)
    (smooth_map ((C.phys w).Γ x).flip (fixed_smooth (N_joint C r) x w)) e e).1
  have hm := (angle_map ((C.phys w).Γ x).flip (fixed_smooth (N_joint C r) x w) e e).1
  have hd := delta_fderiv (N_joint C r) w x e
  rw [hm,show AngularChain.d (fun q => fderiv ℝ (C.N q) x) w e = _ from hd] at h
  exact h

/-- The projection of a fixed tangent vector. -/
theorem delta_vector (e : planeAt w) (a : Ambient) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,Ambient) ∞ (fun q => C.proj q x (C.proj w x a)) w ∧
    AngularChain.d (fun q => C.proj q x (C.proj w x a)) w e =
      -(field C.g x (C.W w x e) (C.proj w x a) • C.N w x) :=
  ⟨smooth_map (ContinuousLinearMap.apply ℝ Ambient (C.proj w x a)) (proj_fixed C r w x),
    ((angle_map (ContinuousLinearMap.apply ℝ Ambient (C.proj w x a))
      (proj_fixed C r w x) e e).1).trans
      (delta_proj_tangent C r w x e a)⟩

/-- The angular derivative of the leaf form on tangent vectors. -/
theorem delta_theta (e : planeAt w) (a b : Ambient) :
    delta C.theta w x e (C.proj w x a) (C.proj w x b) =
      -field C.g x (C.DW w x e (C.proj w x a)) (C.proj w x b) -
        field C.g x (C.W w x e) (C.proj w x a) * C.dlogb w x b := by
  obtain ⟨ha,hda⟩ := delta_vector C r w x e a
  obtain ⟨hb,hdb⟩ := delta_vector C r w x e b
  have hD := DN_fixed C r w x
  have h₁ := angle_bilin (ContinuousLinearMap.id ℝ (Ambient →L[ℝ] Ambient)) hD ha e
  have hs := smooth_bilin (ContinuousLinearMap.id ℝ (Ambient →L[ℝ] Ambient)) hD ha
  have h₂ := angle_bilin (field C.g x) hs hb e
  have h₃ := (angle_neg (smooth_bilin (field C.g x) hs hb) e e).1
  have h₄ := (angle_map ((ContinuousLinearMap.apply ℝ ℝ (C.proj w x b)).comp
    (ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) (C.proj w x a)))
      (fixed_smooth (theta_joint C r) x w) e e).1
  have he : (fun q => (ContinuousLinearMap.apply ℝ ℝ (C.proj w x b)).comp
      (ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) (C.proj w x a)) (C.theta q x)) =
      fun q => -field C.g x (ContinuousLinearMap.id ℝ (Ambient →L[ℝ] Ambient) (C.DN q x)
        (C.proj q x (C.proj w x a))) (C.proj q x (C.proj w x b)) :=
    funext fun q => theta_eq C r q x _ _
  rw [he] at h₄
  refine h₄.symm.trans (h₃.trans ?_)
  rw [h₂,h₁,hda,hdb,show AngularChain.d (fun q => C.DN q x) w e = _ from delta_DN C r w x e]
  simp only [ContinuousLinearMap.id_apply,proj_proj C r]
  rw [dlogb_eq C r,map_neg (C.DN w x),map_smul (C.DN w x),map_neg (field C.g x _),
    map_smul (field C.g x _),DN_normal C r,map_add,map_neg (field C.g x),map_smul (field C.g x),
    _root_.add_apply,_root_.neg_apply,_root_.smul_apply]
  simp only [smul_eq_mul]
  ring

/-- The covariant derivative of the angular derivative of the normal. -/
theorem DW_eq (e : planeAt w) (a c : Ambient) :
    field C.g x (C.DW w x e (C.proj w x a)) c =
      -delta C.theta w x e (C.proj w x a) (C.proj w x c) -
        field C.g x (C.W w x e) (C.proj w x a) * C.dlogb w x c -
        field C.g x (C.N w x) c * field C.g x (C.W w x e) (C.DN w x (C.proj w x a)) := by
  have h := delta_theta C r w x e a c
  have hn := (C.phys w).vector_compatible (domain_all C r w x)
    ((W_smooth C r w e).differentiable (by simp) x)
    ((level_smooth (N_joint C r) w).differentiable (by simp) x) (C.proj w x a)
  have hz : (fun y => (C.phys w).dot y (C.W w y e) (C.N w y)) = fun _ => (0:ℝ) :=
    funext fun y => W_normal C r w y e
  rw [hz,fderiv_fun_const,Pi.zero_apply,_root_.zero_apply] at hn
  change 0 = field C.g x (C.DW w x e (C.proj w x a)) (C.N w x) +
    field C.g x (C.W w x e) (C.DN w x (C.proj w x a)) at hn
  have hc : c = C.proj w x c + field C.g x (C.N w x) c • C.N w x := by
    rw [proj_apply C,sub_add_cancel]
  conv_lhs => rw [hc,map_add,map_smul,smul_eq_mul]
  linear_combination h - field C.g x (C.N w x) c * hn

/-! ## The null form -/

theorem pull_fixed (T : Chart.Form Ambient) : ContMDiffAt (𝓡 2) 𝓘(ℝ,Chart.Form Ambient) ∞
    (fun q => pull T (C.proj q x)) w := by
  have h := smooth_bilin (E := (Ambient →L[ℝ] ℝ) →L[ℝ] Ambient →L[ℝ] ℝ)
    (F := Ambient →L[ℝ] Ambient →L[ℝ] ℝ) (G := Ambient →L[ℝ] Ambient →L[ℝ] ℝ)
    (ContinuousLinearMap.compL ℝ Ambient (Ambient →L[ℝ] ℝ) (Ambient →L[ℝ] ℝ))
    (smooth_map (F := (Ambient →L[ℝ] ℝ) →L[ℝ] Ambient →L[ℝ] ℝ)
      (ContinuousLinearMap.compL ℝ Ambient Ambient ℝ).flip (proj_fixed C r w x))
    (smooth_map (F := Ambient →L[ℝ] Ambient →L[ℝ] ℝ)
      (ContinuousLinearMap.compL ℝ Ambient Ambient (Ambient →L[ℝ] ℝ) T)
      (proj_fixed C r w x))
  exact h

/-- The angular derivative of the null form on tangent vectors. -/
theorem cChi_eq (e : planeAt w) (a b : Ambient) : C.cChi w x e a b =
    -delta C.theta w x e (C.proj w x a) (C.proj w x b) +
      field C.g x (C.W w x e) (C.proj w x a) * field C.k x (C.N w x) (C.proj w x b) +
      field C.g x (C.W w x e) (C.proj w x b) * field C.k x (C.proj w x a) (C.N w x) := by
  obtain ⟨ha,hda⟩ := delta_vector C r w x e a
  obtain ⟨hb,hdb⟩ := delta_vector C r w x e b
  let L : Chart.Form Ambient →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (C.proj w x b)).comp
    (ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) (C.proj w x a))
  have ht := smooth_neg (fixed_smooth (theta_joint C r) x w)
  have hk := smooth_neg (pull_fixed C r w x (field C.k x))
  have hs := (angle_add ht hk e e).1
  have h₁ := (angle_neg (fixed_smooth (theta_joint C r) x w) e e).1
  have h₂ := (angle_neg (pull_fixed C r w x (field C.k x)) e e).1
  have h₃ := (angle_map L (pull_fixed C r w x (field C.k x)) e e).1
  have h₄ := angle_bilin (field C.k x) ha hb e
  have hc : (fun q => C.chi q x) = fun q => -C.theta q x + -pull (field C.k x) (C.proj q x) :=
    funext fun q => sub_eq_add_neg _ _
  have hd : delta C.chi w x e = -delta C.theta w x e +
      -AngularChain.d (fun q => pull (field C.k x) (C.proj q x)) w e := by
    rw [delta,hc,hs,h₁,h₂]
    rfl
  change delta C.chi w x e (C.proj w x a) (C.proj w x b) = _
  have hl : L (AngularChain.d (fun q => pull (field C.k x) (C.proj q x)) w e) = _ :=
    h₃.symm.trans h₄
  rw [hd]
  change -delta C.theta w x e (C.proj w x a) (C.proj w x b) +
    -L (AngularChain.d (fun q => pull (field C.k x) (C.proj q x)) w e) = _
  rw [hl,hda,hdb,proj_proj C r,proj_proj C r,map_neg (field C.k x),map_smul (field C.k x),
    map_neg (field C.k x _),map_smul (field C.k x _),_root_.neg_apply,_root_.smul_apply]
  simp only [smul_eq_mul]
  ring

/-! ## The torsion -/

theorem delta_logb (e : planeAt w) (y : Ambient) :
    delta (fun q y => Real.log (C.b q y)) w y e = (C.b w y)⁻¹ * delta C.b w y e := by
  have h := AngularChain.first_at (A := Real.log) (z := fun q => C.b q y) (w := w)
    (Real.contDiffAt_log.mpr (b_pos C r w y).ne') (fixed_smooth (bridge_smooth C r).1 y w) e
  refine h.trans ?_
  rw [(Real.hasDerivAt_log (b_pos C r w y).ne').hasFDerivAt.fderiv]
  exact mul_comm _ _

/-- The angular derivative of the torsion on tangent vectors. -/
theorem cZeta_eq (e : planeAt w) (a : Ambient) : C.cZeta w x e a =
    field C.k x (C.W w x e) (C.proj w x a) -
      field C.g x (C.W w x e) (C.proj w x a) * field C.k x (C.N w x) (C.N w x) +
      (C.b w x)⁻¹ * C.dP w x (fun y => delta C.b w y e) a -
      (C.b w x)⁻¹ * delta C.b w x e * C.dlogb w x a -
      field C.g x (C.W w x e) (C.proj w x a) * ((C.b w x)⁻¹ * C.normal w x (C.b w)) := by
  obtain ⟨ha,hda⟩ := delta_vector C r w x e a
  let J : Sphere → Ambient → ℝ := fun q y => Real.log (C.b q y)
  have hJ := logb_joint C r
  have hk := smooth_map (field C.k x) (fixed_smooth (N_joint C r) x w)
  have hD := fixed_smooth (J := fun z y => fderiv ℝ (J z) y) (joint_fderiv hJ) x w
  have hS := smooth_add hk hD
  have hz := smooth_bilin (ContinuousLinearMap.compL ℝ Ambient Ambient ℝ) hS (proj_fixed C r w x)
  have h₁ := (angle_map (ContinuousLinearMap.apply ℝ ℝ (C.proj w x a)) hz e e).1
  have h₂ := angle_bilin (ContinuousLinearMap.id ℝ (Ambient →L[ℝ] ℝ)) hS ha e
  have h₃ := (angle_add hk hD e e).1
  have h₄ := (angle_map (field C.k x) (fixed_smooth (N_joint C r) x w) e e).1
  have h₅ := delta_fderiv (J := J) hJ w x e
  have hc : (fun q => C.zeta q x) = fun q => ContinuousLinearMap.compL ℝ Ambient Ambient ℝ
      (field C.k x (C.N q x) + fderiv ℝ (J q) x) (C.proj q x) := by
    funext q
    ext v
    rfl
  have hb := (level_smooth (bridge_smooth C r).1 w).differentiable (by simp) x
  have hdb := (delta_smooth (bridge_smooth C r).1 w e).differentiable (by simp) x
  have hn := (b_pos C r w x).ne'
  have hl : fderiv ℝ (J w) x = (C.b w x)⁻¹ • fderiv ℝ (C.b w) x := fderiv.log hb hn
  have hq : fderiv ℝ (fun y => delta J w y e) x =
      (C.b w x)⁻¹ • fderiv ℝ (fun y => delta C.b w y e) x -
        ((C.b w x)⁻¹ * delta C.b w x e) • fderiv ℝ (J w) x := by
    have hf : (fun y => delta J w y e) = fun y => (C.b w y)⁻¹ * delta C.b w y e :=
      funext fun y => delta_logb C r w e y
    have hi : HasFDerivAt (fun y => (C.b w y)⁻¹)
        (-(C.b w x ^ 2)⁻¹ • fderiv ℝ (C.b w) x) x :=
      (hasDerivAt_inv hn).comp_hasFDerivAt x hb.hasFDerivAt
    rw [hf,hl]
    refine (hi.mul hdb.hasFDerivAt).fderiv.trans ?_
    ext v
    simp only [_root_.add_apply,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
    field_simp
    ring
  change delta C.zeta w x e (C.proj w x a) = _
  rw [delta,hc]
  refine h₁.symm.trans ?_
  change AngularChain.d (fun q => ContinuousLinearMap.id ℝ (Ambient →L[ℝ] ℝ)
    (field C.k x (C.N q x) + fderiv ℝ (J q) x) (C.proj q x (C.proj w x a))) w e = _
  rw [h₂,h₃,h₄,hda,show AngularChain.d (fun q => fderiv ℝ (J q) x) w e = _ from h₅,hq]
  simp only [ContinuousLinearMap.id_apply,proj_proj C r,_root_.add_apply,_root_.sub_apply,
    _root_.smul_apply,map_neg,map_smul,smul_eq_mul]
  have h₆ : fderiv ℝ (J w) x (C.N w x) = (C.b w x)⁻¹ * C.normal w x (C.b w) := by
    rw [hl]
    rfl
  rw [h₆]
  change field C.k x (C.W w x e) (C.proj w x a) + ((C.b w x)⁻¹ *
    C.dP w x (fun y => delta C.b w y e) a - (C.b w x)⁻¹ * delta C.b w x e * C.dlogb w x a) + _ = _
  ring

end Pointwise
end Curvature.Optical.InitialCap
