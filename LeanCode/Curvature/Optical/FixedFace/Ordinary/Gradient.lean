import Curvature.Optical.FixedFace.Data
import Curvature.Optical.SectionCurl.Commutator.Calculus

/-!
# The derivative of a transported section covector

Lemma `st:fd109-2:transported-gradient`. The coordinate derivatives of a scalar on the face commute,
the caps included, and the projected connection along `∂_t = nL` acts on the section coordinate
vectors by `nχ^♯`. Hence `∇^P_{nL}d_Pf = d_P(nLf) - nχ·d_Pf`. Division by n gives the row for L,
in which the derivative of n contributes `(Lf)d_P log n`.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open Chart (Form)
open Cylinder (Base domain)
open Heat.Plane (X)
open PlaneEnergy (form form_smul)
open Sharp.Frame (SlabField Smooth)

variable {K s : ℝ} (H : PlaneEnergy K s) {f g : Base → ℝ} {z : Base}

/-- The section differential `d_Pf` of a scalar on the face, on section vectors. -/
def dP (f : Base → ℝ) (z : Base) : X →L[ℝ] ℝ := fderiv ℝ (fun y => f (z.1,y)) z.2

/-- The derivative of a scalar on the face along `∂_t = nL`. -/
def dt (s : ℝ) (f : Base → ℝ) (z : Base) : ℝ := fderivWithin ℝ f (domain s) z (1,0)

/-- The section vector dual to a covector. -/
def sharp (z : Base) (a : X →L[ℝ] ℝ) : X := ((H.P z.1).g z.2).inverse a

/-- The covector `Q(·,a^♯)`. -/
def contract (Q : Base → Form X) (a : Base → X →L[ℝ] ℝ) (z : Base) : X →L[ℝ] ℝ :=
  (Q z).flip (sharp H z (a z))

theorem contract_apply (Q : Base → Form X) (a : Base → X →L[ℝ] ℝ) (w : X) :
    contract H Q a z w = Q z w (sharp H z (a z)) := rfl

theorem sharp_pair (z : Base) (a : X →L[ℝ] ℝ) (w : X) : (H.P z.1).g z.2 (sharp H z a) w = a w :=
  DFunLike.congr_fun (((H.P z.1).chart.invertible z.2 (mem_univ _)).self_apply_inverse a) w

theorem form_neg {r : ℕ} (U : Tensor X 0 r) (w : Fin r → X) : form (-U) w = -form U w :=
  congrFun (congrArg DFunLike.coe (map_neg (Tensor.covariantEquiv X r) U)) w

theorem form_sub {r : ℕ} (U W : Tensor X 0 r) (w : Fin r → X) :
    form (U-W) w = form U w - form W w :=
  congrFun (congrArg DFunLike.coe (map_sub (Tensor.covariantEquiv X r) U W)) w

theorem gradient_scalar (f : Base → ℝ) : H.gradient (scalar f) = covector (dP f) := by
  funext z
  refine form_ext fun w => ?_
  have h := H.spatial_scalar (scalar f) z (w 0)
  have h0 := form_insert (H.gradient (scalar f) z) (w 0) Fin.elim0
  have hw : (Fin.cons (w 0) (Fin.elim0 : Fin 0 → X) : Fin 1 → X) = w :=
    funext fun i => by fin_cases i; rfl
  rw [hw] at h0
  rw [← h0,form_covector]
  have h1 (U : Tensor X 0 0) : form U Fin.elim0 = Tensor.scalarEquiv X U := by
    have := form_scalar (z := z) (fun _ => Tensor.scalarEquiv X U) Fin.elim0
    rwa [scalar,LinearEquiv.symm_apply_apply] at this
  rw [h1,h]
  refine congrArg (fun F : X → ℝ => fderiv ℝ F z.2 (w 0)) (funext fun x => ?_)
  exact LinearEquiv.apply_symm_apply _ _

section Smooth

variable (hf : ContDiffOn ℝ ∞ f (domain s)) (hz : z ∈ domain s)

include hf hz

theorem dP_eq (hs : 0 < s) (w : X) : dP f z w = fderivWithin ℝ f (domain s) z (0,w) :=
  (SectionCurl.Commutator.D_space (J := Time.Domain.closedInterval hs) hf hz w).symm

theorem dt_deriv : HasDerivWithinAt (fun r => f (r,z.2)) (dt s f z) (Icc 0 s) z.1 :=
  (hf.differentiableOn (by simp) z hz).hasFDerivWithinAt.comp_hasDerivWithinAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)).hasDerivWithinAt
      fun _ hr => mk_mem_prod hr (mem_univ _)

/-- The coordinate derivative along `∂_t` is `nLf`. -/
theorem dt_eq : dt s f z = H.n z * H.L f z := by
  have hn : H.n z ≠ 0 := ((by norm_num : (0:ℝ) < 1/2).trans_le (H.lapse z hz).1).ne'
  rw [PlaneEnergy.L,(dt_deriv hf hz).derivWithin (uniqueDiffOn_Icc H.time.1 _ hz.1),
    mul_inv_cancel_left₀ hn]

omit hz in
theorem dt_smooth (hs : 0 < s) : ContDiffOn ℝ ∞ (dt s f) (domain s) :=
  SectionCurl.Commutator.D_smooth (J := Time.Domain.closedInterval hs)
    SectionCurl.Commutator.T hf

omit hz in
theorem dP_smooth (hs : 0 < s) : ContDiffOn ℝ ∞ (dP f) (domain s) :=
  ((hf.fderivWithin (SectionCurl.Commutator.unique (Time.Domain.closedInterval hs))
    (m := ∞) (by simp)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ X))).congr fun _ hy =>
        ContinuousLinearMap.ext fun w => dP_eq hf hy hs w

/-- The coordinate derivatives of a scalar on the face commute, also at the caps. -/
theorem mixed_deriv (hs : 0 < s) (w : X) : HasDerivWithinAt (fun r => dP f (r,z.2) w)
    (dP (dt s f) z w) (Icc 0 s) z.1 := by
  let J := Time.Domain.closedInterval hs
  have hd := SectionCurl.Commutator.D_smooth (J := J) (SectionCurl.Commutator.Z w) hf
  have h := dt_deriv (s := s) (f := fun y => fderivWithin ℝ f (domain s) y (0,w)) hd hz
  have he : dt s (fun y => fderivWithin ℝ f (domain s) y (0,w)) z = dP (dt s f) z w :=
    (SectionCurl.Commutator.mixed (J := J) hf hz SectionCurl.Commutator.T
      (SectionCurl.Commutator.Z w)).trans (dP_eq (dt_smooth hf hs) hz hs w).symm
  rw [he] at h
  exact h.congr_of_mem (fun r hr => dP_eq hf (z := (r,z.2)) ⟨hr,mem_univ _⟩ hs w) hz.1

end Smooth

section Rule

variable (hf : ContDiffOn ℝ ∞ f (domain s)) (hz : z ∈ domain s)
include hf hz

/-- The derivative of a section differential along `∂_t`, for the connection of a plane energy. -/
theorem Dt_gradient (w : Fin 1 → X) : form (H.Dt (H.gradient (scalar f)) z) w =
    dP (dt s f) z (w 0) - dP f z (H.A z (w 0)) := by
  have hs := H.time.1
  have hF : Smooth s (covector (dP f)) := covector_smooth (dP_smooth hf hs)
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => X) ℝ w).hasFDerivAt
    |>.comp_hasDerivWithinAt z.1 (PlaneEnergy.time_form hF hz H.A)
  have he : (fun r => form (covector (dP f) (r,z.2)) w) = fun r => dP f (r,z.2) (w 0) :=
    funext fun r => form_covector (dP f) w
  have h' := (uniqueDiffOn_Icc hs _ hz.1).eq_deriv _ h
    (he ▸ mixed_deriv hf hz hs (w 0))
  rw [ContinuousMultilinearMap.apply_apply,add_apply,Chart.slotAction_apply,Fin.sum_univ_one,
    form_covector,Function.update_self] at h'
  rw [gradient_scalar,← h']
  exact (add_sub_cancel_right _ _).symm

/-- The row for the unit generator. The derivative of n contributes the covector `d_P log n`. -/
theorem DL_gradient (w : Fin 1 → X) : form (H.DL (H.gradient (scalar f)) z) w =
    dP (H.L f) z (w 0) + H.L f z * dP (fun y => Real.log (H.n y)) z (w 0) -
      (H.n z)⁻¹ * dP f z (H.A z (w 0)) := by
  have hs := H.time.1
  have hp (y : Base) (hy : y ∈ domain s) : 0 < H.n y :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (H.lapse y hy).1
  have hm (y : X) : ((z.1,y) : Base) ∈ domain s := ⟨hz.1,mem_univ _⟩
  have hL : ContDiffOn ℝ ∞ (H.L f) (domain s) :=
    ((H.smooth.inv fun y hy => (hp y hy).ne').mul (dt_smooth hf hs)).congr fun y hy => by
      rw [Pi.inv_apply,dt_eq H hf hy,inv_mul_cancel_left₀ (hp y hy).ne']
  have hd {u : Base → ℝ} (hu : ContDiffOn ℝ ∞ u (domain s)) :
      DifferentiableAt ℝ (fun y => u (z.1,y)) z.2 :=
    (SectionCurl.Commutator.slice_smooth (J := Time.Domain.closedInterval hs) hu
      hz.1).differentiable (by simp) _
  have h₁ : dP (dt s f) z = H.n z • dP (H.L f) z + H.L f z • dP H.n z := by
    have he : (fun y => dt s f (z.1,y)) = fun y => H.n (z.1,y) * H.L f (z.1,y) :=
      funext fun y => dt_eq H hf (hm y)
    rw [dP,he]
    exact fderiv_fun_mul (hd H.smooth) (hd hL)
  have h₂ : dP (fun y => Real.log (H.n y)) z = (H.n z)⁻¹ • dP H.n z :=
    ((hd H.smooth).hasFDerivAt.log (hp z hz).ne').fderiv
  have hn := (hp z hz).ne'
  rw [PlaneEnergy.DL,form_smul,Dt_gradient H hf hz,h₁,h₂]
  simp only [add_apply,smul_apply,smul_eq_mul]
  field_simp

end Rule

namespace Charts

variable {S Λ η : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) (hs : s ∈ Ioc 0 S)

/-- The endomorphism `nχ^♯` is dual to the contraction with χ in its second slot. -/
theorem drift_contract (hz : z ∈ domain s) (a : X →L[ℝ] ℝ) (w : X) :
    a (C.drift v z w) = B.n (C.faceIn v z) * C.chi v z w (sharp (C.plane v hs) z a) := by
  have ht := times_mem hs hz
  have hg : ((C.plane v hs).P z.1).g z.2 = C.gamma v z := C.sections_eq v hs hz.1 z.2
  have h := sharp_pair (C.plane v hs) z a (C.drift v z w)
  rw [hg,C.gamma_symm v ht,C.drift_pair v ht] at h
  exact h.symm

/-- The derivative of a transported section covector, `∇^P_{nL}d_Pf = d_P(nLf) - nχ·d_Pf` with
`χ·d_Pf = χ(·,(d_Pf)^♯)`, on the closed face. The derivative `dt` along the face is `nLf`. -/
theorem transported_gradient (hf : ContDiffOn ℝ ∞ f (domain s)) (hz : z ∈ domain s) :
    (C.plane v hs).Dt ((C.plane v hs).gradient (scalar f)) z =
      covector (dP (dt s f)) z -
        B.n (C.faceIn v z) • covector (contract (C.plane v hs) (C.chi v) (dP f)) z := by
  refine form_ext fun w => ?_
  rw [Dt_gradient _ hf hz,form_sub,form_smul,form_covector,form_covector,contract_apply]
  exact congrArg (dP (dt s f) z (w 0) - ·) (C.drift_contract v hs hz (dP f z) (w 0))

/-- The row for the unit generator, `∇^P_Ld_Pf = d_P(Lf) + (Lf)v - χ·d_Pf` with `v = d_P log n`. -/
theorem transported_generator (hf : ContDiffOn ℝ ∞ f (domain s)) (hz : z ∈ domain s) :
    (C.plane v hs).DL ((C.plane v hs).gradient (scalar f)) z =
      covector (dP ((C.plane v hs).L f)) z + (C.plane v hs).L f z •
        covector (dP fun y => Real.log (B.n (C.faceIn v y))) z -
          covector (contract (C.plane v hs) (C.chi v) (dP f)) z := by
  have hn : B.n (C.faceIn v z) ≠ 0 := (B.n_pos (C.faceIn_maps v hs hz)).ne'
  refine form_ext fun w => ?_
  rw [DL_gradient _ hf hz,form_sub,form_add,form_smul,form_covector,form_covector,form_covector,
    contract_apply]
  refine congrArg (fun x => dP ((C.plane v hs).L f) z (w 0) + (C.plane v hs).L f z *
    dP (fun y => Real.log (B.n (C.faceIn v y))) z (w 0) - x) ?_
  refine (congrArg ((B.n (C.faceIn v z))⁻¹ * ·) (C.drift_contract v hs hz _ _)).trans ?_
  exact inv_mul_cancel_left₀ hn _

end Charts
end Curvature.Optical.FixedFace
