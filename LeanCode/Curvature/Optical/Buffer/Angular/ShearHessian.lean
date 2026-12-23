import Curvature.Optical.Buffer.Angular.PhaseBox
import Curvature.Optical.Buffer.Angular.ShearGradient
import Curvature.Optical.Buffer.ExteriorInput

/-!
# The null second form through the spatial Hessian of the phase

For `st:fd115-1:exterior-shear`. With `m = D_xu` and the connection coefficients Γ of the slice put
`H(v,w) = ⟨∂_vm,w⟩ - ⟨m,Γ(v,w)⟩`. The spacetime Hessian of the phase on slice vectors is
`H + b⁻¹k`, since `g(𝐃_XY,T) = k(X,Y)` on constant slice fields and `Tu = b⁻¹`. Hence
`χ(X,Y) = -(bH+k)(ΠX,ΠY)`, where the derivative of b pairs to zero with ΠY.
-/

open IsManifold Module Set
open scoped ContDiff Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Atlas (coefficients)
open Chart (Form Lin christoffel)
open NormalData (momentum column column_apply)
open Slab (side)

/-- The form `(v,w) ↦ ⟨Av,w⟩ - ⟨m,Γ(v,w)⟩`. -/
def hessForm (A : Space →L[ℝ] Space) (m : Space) (Γ : Space →L[ℝ] Space →L[ℝ] Space) :
    Form Space :=
  (innerSL ℝ).comp A - (ContinuousLinearMap.compL ℝ Space Space ℝ (innerSL ℝ m)).comp Γ

theorem hessForm_apply (A : Space →L[ℝ] Space) (m : Space) (Γ : Space →L[ℝ] Space →L[ℝ] Space)
    (v w : Space) : hessForm A m Γ v w = ⟪A v,w⟫ - ⟪m,Γ v w⟫ := rfl

theorem hessForm_sub (A A' : Space →L[ℝ] Space) (m m' : Space)
    (Γ : Space →L[ℝ] Space →L[ℝ] Space) :
    hessForm A m Γ - hessForm A' m' Γ = hessForm (A - A') (m - m') Γ := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [sub_apply,sub_apply,hessForm_apply,hessForm_apply,hessForm_apply,sub_apply,inner_sub_left,
    inner_sub_left]
  ring

theorem hessForm_norm (A : Space →L[ℝ] Space) (m : Space) (Γ : Space →L[ℝ] Space →L[ℝ] Space) :
    ‖hessForm A m Γ‖ ≤ ‖A‖ + ‖m‖ * ‖Γ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
  rw [hessForm_apply]
  have h₁ : ‖⟪A v,w⟫‖ ≤ ‖A‖ * ‖v‖ * ‖w‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg w))
  have h₂ : ‖⟪m,Γ v w⟫‖ ≤ ‖m‖ * (‖Γ‖ * ‖v‖ * ‖w‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (Γ.le_opNorm₂ v w) (norm_nonneg m))
  refine (_root_.norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

variable {J : Time.Domain} {D : NormalSlab J Space Space}

/-- `H = ∂m - ⟨m,Γ⟩` for `m = D_xu` and the connection coefficients of the slice. -/
def spatialHess (P : SpherePhase D) (θ : Sphere) (p : ℝ × Space) : Form Space :=
  hessForm (fderiv ℝ (fun y => momentum P.u p.1 y θ) p.2) (momentum P.u p.1 p.2 θ)
    (christoffel (fun x => D.slice (p.1,x)) p.2)

/-- `Πv = v - g(v,N)N` on slice vectors. -/
def sliceProj (P : SpherePhase D) (θ : Sphere) (p : ℝ × Space) (v : Space) : Space :=
  v - D.slice p v (PhaseSlab.normal P p θ) • PhaseSlab.normal P p θ

variable {p : ℝ × Space} (hp : p.1 ∈ J.carrier) (P : SpherePhase D) (θ : Sphere)

theorem proj_slice (v : Space) : P.proj p θ ((0:ℝ),v) = ((0:ℝ),sliceProj P θ p v) := by
  refine (proj_spatial P θ (fun _ => v) p).trans (Prod.ext ?_ rfl)
  change (0:ℝ) - _ * 0 = 0
  rw [mul_zero,sub_zero]

include hp

omit P θ in
/-- The spatial part of `𝐃_v w` for constant slice fields. -/
theorem cov_constant (v w : Space) : (D.cov p (fun _ => ((0:ℝ),w)) ((0:ℝ),v)).2 =
    christoffel (fun x => D.slice (p.1,x)) p.2 v w := by
  have hχ : chartAt Space p.2 ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := chart_mem_maximalAtlas _
  have h := PhaseSlab.Γ_slice D hχ (z := p) ⟨hp,mem_univ _⟩ v w
  have he : coefficients (chartAt Space p.2) (D.h p.1) = fun x => D.slice (p.1,x) :=
    funext fun x => coefficients_self (D.h p.1) p.2 x
  rw [he,ΓIn,metricIn_space] at h
  rw [cov_space,fderivWithin_const_apply,zero_apply,zero_add]
  exact h

omit P θ in
/-- `g(𝐃_v w,T) = k(v,w)` for constant slice fields. -/
theorem cov_constant_time (v w : Space) :
    D.metric p (D.cov p (fun _ => ((0:ℝ),w)) ((0:ℝ),v)) (D.T p) = D.k p v w := by
  have hY : SmoothVector J fun _ : ℝ × Space => ((0:ℝ),w) := vector_of_contDiff contDiffOn_const
  have h := D.metric_rule hY D.smooth_T hp ((0:ℝ),v)
  have h₀ : (fun q : ℝ × Space => D.metric q ((0:ℝ),w) (D.T q)) = fun _ => 0 :=
    funext fun q => D.space_time q _ _
  have h₁ : diff (E := Space) J (fun _ : ℝ × Space => (0:ℝ)) p = 0 := by
    rw [diff_space,fderivWithin_const_apply]
  rw [h₀,h₁,zero_apply] at h
  have h₂ : D.metric p ((0:ℝ),w) (D.cov p D.T ((0:ℝ),v)) =
      D.metric p (D.cov p D.T ((0:ℝ),v)) ((0:ℝ),w) := by
    rw [PhaseSlab.metric_slice,PhaseSlab.metric_slice]
    have hs (x y : Space) : D.slice p x y = D.slice p y x := (D.riemannian p.1 hp).symm p.2 x y
    rw [hs]
    ring
  rw [NormalSlab.k_apply,← h₂]
  linarith

theorem momentum_contDiff : ContDiff ℝ ∞ fun y => momentum P.u p.1 y θ := by
  have h : ContDiff ℝ ∞ fun y => P.u (p.1,y,θ) :=
    contMDiff_iff_contDiff.mp (PhaseSlab.slice_smooth P (mem_univ θ) hp)
  exact (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp
    (h.fderiv_right (m := ∞) (by simp))

/-- `Hess u(v,w) = H(v,w) + b⁻¹k(v,w)` on slice vectors. -/
theorem hessian_slice (v w : Space) : hessian D (P.phase θ) p ((0:ℝ),v) ((0:ℝ),w) =
    spatialHess P θ p v w + (P.b p θ)⁻¹ * D.k p v w := by
  have hq : p ∈ side J.carrier Space := ⟨hp,mem_univ _⟩
  have hL := P.laws hp (mem_univ θ)
  have hS : SmoothFunction J Space (P.phase θ) := P.smooth_phase (mem_univ θ)
  have hu : ContDiffOn ℝ ∞ (P.phase θ) (side J.carrier Space) := function_contDiff hS
  have hm := momentum_contDiff hp P θ
  have hd (x y : Space) : diff J (P.phase θ) (p.1,x) ((0:ℝ),y) = ⟪momentum P.u p.1 x θ,y⟫ := by
    refine (PhaseSlab.diff_slice hS (p := (p.1,x)) hp D y).trans ?_
    rw [mvfderiv,mfderiv_eq_fderiv]
    exact (column_apply (fderiv ℝ (fun z => P.u (p.1,z,θ)) x) y).symm
  have h₁ : diff J (fun q => diff J (P.phase θ) q ((0:ℝ),w)) p ((0:ℝ),v) =
      ⟪fderiv ℝ (fun y => momentum P.u p.1 y θ) p.2 v,w⟫ := by
    have hs : SmoothFunction J Space fun q => diff J (P.phase θ) q ((0:ℝ),w) :=
      function_of_contDiff ((hu.fderivWithin (side_unique J) (m := ∞) (by simp)).clm_apply
        contDiffOn_const)
    refine (PhaseSlab.diff_slice hs hp D v).trans ?_
    rw [mvfderiv,mfderiv_eq_fderiv,show (fun x => diff J (P.phase θ) (p.1,x) ((0:ℝ),w)) =
      fun x => ⟪momentum P.u p.1 x θ,w⟫ from funext fun x => hd x w]
    refine (fderiv_inner_apply ℝ (hm.differentiable (by simp) p.2)
      (differentiableAt_const w) v).trans ?_
    rw [fderiv_fun_const]
    simp
  set Z := D.cov p (fun _ => ((0:ℝ),w)) ((0:ℝ),v) with hZ
  have h₂ : Z = ((0:ℝ),Z.2) - D.k p v w • D.T p := by
    have h := PhaseSlab.covE_projection D hp (fun _ => w) ((0:ℝ),v)
    rw [covE_snd hp,← hZ,cov_constant_time hp] at h
    exact (eq_sub_of_add_eq h.symm)
  have h₃ : diff J (P.phase θ) p (D.T p) = (P.b p θ)⁻¹ := by
    have h := hL.LT
    change D.metric p (P.L p θ) (D.T p) = -1 at h
    rw [PhaseSlab.du_pair P hp (mem_univ θ),h]
    ring
  have h₄ : diff J (P.phase θ) p Z = ⟪momentum P.u p.1 p.2 θ,
      christoffel (fun x => D.slice (p.1,x)) p.2 v w⟫ - (P.b p θ)⁻¹ * D.k p v w := by
    rw [h₂,map_sub,map_smul,h₃,hZ,cov_constant hp v w,smul_eq_mul,mul_comm]
    exact congrArg (· - _) (hd p.2 _)
  rw [hessian,h₁,h₄,spatialHess,hessForm_apply]
  ring

/-- `χ(X,Y) = -(bH+k)(ΠX,ΠY)` on slice vectors. -/
theorem chi_slice (v w : Space) : (P.jet p θ).chi ((0:ℝ),v) ((0:ℝ),w) =
    -((P.b p θ • spatialHess P θ p + D.k p) (sliceProj P θ p v) (sliceProj P θ p w)) := by
  have hL := P.laws hp (mem_univ θ)
  have h₁ := hessian_slice hp P θ (sliceProj P θ p v) (sliceProj P θ p w)
  rw [hessian_phase P θ hp,← proj_slice P θ v,← proj_slice P θ w] at h₁
  have h₂ : D.metric p (P.L p θ) (P.proj p θ ((0:ℝ),w)) = 0 := hL.L_pair _
  rw [h₂,mul_zero,zero_add] at h₁
  have hb := (P.b_pos hp (mem_univ θ)).ne'
  have h₃ : (P.jet p θ).chi ((0:ℝ),v) ((0:ℝ),w) =
      D.metric p ((P.jet p θ).DL (P.proj p θ ((0:ℝ),v))) (P.proj p θ ((0:ℝ),w)) := rfl
  rw [h₃,add_apply,add_apply,smul_apply,smul_apply,smul_eq_mul]
  have h₄ := congrArg (fun r => -(P.b p θ * r)) h₁
  simp only [mul_neg,neg_neg,mul_add] at h₄
  rw [mul_inv_cancel_left₀ hb,mul_inv_cancel_left₀ hb] at h₄
  rw [h₄]

/-- `|Πv| ≤ |v|`. -/
theorem sliceProj_length (v : Space) : D.length p (sliceProj P θ p v) ≤ D.length p v := by
  have hs (x y : Space) : D.slice p x y = D.slice p y x := (D.riemannian p.1 hp).symm p.2 x y
  have hN := PhaseSlab.normal_unit P hp (mem_univ θ)
  refine Real.sqrt_le_sqrt ?_
  change D.slice p (sliceProj P θ p v) (sliceProj P θ p v) ≤ D.slice p v v
  rw [sliceProj]
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
  rw [hN,hs (PhaseSlab.normal P p θ) v]
  nlinarith [sq_nonneg (D.slice p v (PhaseSlab.normal P p θ))]

/-- `|(Π_ω-Π_ν)v| ≤ 2|v||N_ω-N_ν|`. -/
theorem sliceProj_increment (ν : Sphere) (v : Space) :
    D.length p (sliceProj P θ p v - sliceProj P ν p v) ≤ 2 * (D.length p v *
      D.length p (PhaseSlab.normal P p θ - PhaseSlab.normal P p ν)) := by
  set N := PhaseSlab.normal P p θ with hN
  set N' := PhaseSlab.normal P p ν with hN'
  have e : sliceProj P θ p v - sliceProj P ν p v =
      (-D.slice p v (N - N')) • N + (-D.slice p v N') • (N - N') := by
    rw [sliceProj,sliceProj,← hN,← hN',map_sub]
    module
  have l₁ : D.length p N = 1 := normal_length_one hp
  have l₂ : D.length p N' = 1 := normal_length_one hp
  have h₁ := slice_abs_le (D := D) hp v (N - N')
  have h₂ := slice_abs_le (D := D) hp v N'
  rw [l₂,mul_one] at h₂
  have n : 0 ≤ D.length p (N - N') := Real.sqrt_nonneg _
  rw [e]
  refine (PhaseSlab.length_add_le hp _ _).trans ?_
  rw [PhaseSlab.length_smul,PhaseSlab.length_smul,abs_neg,abs_neg,l₁,mul_one]
  linarith [mul_le_mul_of_nonneg_right h₂ n]

end Curvature.Optical.Buffer
