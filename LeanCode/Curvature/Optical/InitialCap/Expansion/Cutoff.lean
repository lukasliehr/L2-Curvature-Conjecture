import Curvature.Initial.Cap.Outer.Cutoff
import Curvature.Optical.InitialCap.Expansion.First

/-!
# Normal derivatives of the lapse and of the expansion

Step 2 of Lemma `st:fd096-3:expansion`. In the core the expansion is the lapse minus one and the
normal derivative of the lapse has a half order trace on every level. Outside the core the first
derivatives of both fields are bounded in the first Sobolev space. A fixed cutoff joins the two
descriptions on the sections.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis Gradient classicalGradient)
open Sharp (X)
open DiagonalCaps (H1real)
open CutTrace (Weak)
open Cap.Outer (ρ)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The lapse is smooth. -/
theorem b_smooth (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere) :
    ContDiff ℝ ∞ (C.b w) := level_smooth (bridge_smooth C r).1 w

theorem N_smooth (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere) :
    ContDiff ℝ ∞ (C.N w) := level_smooth (N_joint C r) w

theorem field_smooth {g : Field} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (field g) :=
  (matrixForm 3).contDiff.comp hg

theorem inverse_smooth (C : Slice) (r : Bounds.Regular C.g C.u) :
    ContDiff ℝ ∞ (fun x => (field C.g x).inverse) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨L,hL⟩ := r.cartesian.invertible (mem_univ x)
  have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := Ambient)
      (M₂ := Ambient →L[ℝ] ℝ)) (field C.g x) := by
    rw [show field C.g x = L from hL.symm]
    exact contDiffAt_map_inverse L
  exact h.comp x (field_smooth C.metric.smooth).contDiffAt

theorem proj_smooth (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere) :
    ContDiff ℝ ∞ (C.proj w) := by
  have h := (field_smooth C.metric.smooth).clm_apply (N_smooth C r w)
  exact contDiff_const.sub (h.smulRight (N_smooth C r w))

theorem chi_smooth (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere) :
    ContDiff ℝ ∞ (C.chi w) := by
  have hp := proj_smooth C r w
  have hk : ContDiff ℝ ∞ (fun x => pull (field C.k x) (C.proj w x)) := by
    have h := (((ContinuousLinearMap.compL ℝ Ambient Ambient ℝ).flip).contDiff.comp hp).clm_comp
      ((field_smooth C.second).clm_comp hp)
    exact h
  exact (level_smooth (theta_joint C r) w).neg.sub hk

/-- The expansion is smooth. -/
theorem tau_smooth (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere) :
    ContDiff ℝ ∞ (C.tau w) :=
  (Chart.traceL (E := Ambient)).contDiff.comp ((inverse_smooth C r).clm_comp (chi_smooth C r w))

/-- The square norm of the unit disc. -/
def discSize : ℝ := (eLpNorm (fun _ : X => (1:ℝ)) 2 (volume.restrict (closedBall (0:X) 1))).toReal

theorem disc_two {E : Type*} [NormedAddCommGroup E] {f : X → E} {B : ℝ} (hB : 0 ≤ B)
    (hz : ∀ y ∉ closedBall (0:X) 1, f y = 0) (hb : ∀ y, ‖f y‖ ≤ B) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (B * discSize) := by
  haveI : IsFiniteMeasure (volume.restrict (closedBall (0:X) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hf : eLpNorm (fun _ : X => (1:ℝ)) 2 (volume.restrict (closedBall (0:X) 1)) ≠ ⊤ :=
    (memLp_const (1:ℝ)).eLpNorm_lt_top.ne
  have hs := eLpNorm_restrict_eq_of_support_subset (p := 2) (μ := volume)
    (Function.support_subset_iff'.mpr hz)
  rw [← hs,ENNReal.ofReal_mul hB,discSize,ENNReal.ofReal_toReal hf]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (Eventually.of_forall fun y => by
    rw [← ofReal_norm (1:ℝ),norm_one,ENNReal.ofReal_one,mul_one,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb y)) 2

namespace Family
variable {ι : Type*} (F : Family ι)

/-- The bounds for the first derivatives of the lapse and the expansion. The function `q` is the
half order trace of the normal derivative in the core. -/
structure Normal where
  B : ℝ
  nonneg : 0 ≤ B
  near : ∀ i x, |(F.C i).tau (F.w i) x| ≤ B * F.η i
  core : ∀ i, ∀ x ∈ ball (0:Ambient) (3/4),
    (F.C i).tau (F.w i) x = (F.C i).b (F.w i) x - 1
  outer_tau : ∀ i, H1real (fun x => (1 - ρ x) • classicalGradient ((F.C i).tau (F.w i)) x) ≤
    ENNReal.ofReal (B * F.η i)
  outer_b : ∀ i, H1real (fun x => (1 - ρ x) • classicalGradient ((F.C i).b (F.w i)) x) ≤
    ENNReal.ofReal (B * F.η i)
  q : ι → X → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (q i)
  weak : ∀ i, Weak (1/2) (q i) (B * F.η i)
  trace : ∀ i y, F.Y i y ∈ ball (0:Ambient) (3/4) →
    (F.C i).normal (F.w i) (F.Y i y) ((F.C i).b (F.w i)) = q i y

/-- The cutoff on the sections. -/
def psi (i : ι) (y : X) : ℝ := ρ (F.Y i y)

theorem norm_Y (i : ι) (y : X) : ‖y‖ ≤ ‖F.Y i y‖ := by
  have h : F.Y i y = ((F.S i).L y).val + (F.S i).f y • (F.w i).val := (F.S i).X_eq y
  have hs : ‖F.Y i y‖^2 = ‖y‖^2 + (F.S i).f y^2 := by
    rw [h,norm_add_sq_real,inner_smul_right,real_inner_comm,plane_inner,Submodule.norm_coe,
      (F.S i).L.norm_map,norm_smul,norm_eq_of_mem_sphere,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  exact le_of_sq_le_sq (by linarith [sq_nonneg ((F.S i).f y)]) (norm_nonneg _)

theorem psi_smooth (i : ι) : ContDiff ℝ ∞ (F.psi i) := Cap.Outer.cutoff.1.comp (F.Y_smooth i)

theorem psi_mem (i : ι) (y : X) : F.psi i y ∈ Icc (0:ℝ) 1 := (Cap.Outer.cutoff.2.2 _).1

theorem psi_zero (i : ι) {y : X} (hy : y ∉ closedBall (0:X) 1) : fderiv ℝ (F.psi i) y = 0 := by
  have hn : 1 < ‖y‖ := by
    rwa [mem_closedBall_zero_iff,not_le] at hy
  have he : F.psi i =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(continuous_norm.tendsto y).eventually (lt_mem_nhds hn)] with z hz
    exact (Cap.Outer.cutoff.2.2 _).2.2
      ((show Cap.Outer.r₁ ≤ 1 from by norm_num [Cap.Outer.r₁]).trans (hz.le.trans (F.norm_Y i z)))
  rw [he.fderiv_eq,fderiv_fun_const,Pi.zero_apply]

theorem psi_slope {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x : Ambient, ‖fderiv ℝ ρ x‖ ≤ B) (i : ι) (y : X) :
    ‖fderiv ℝ (F.psi i) y‖ ≤ B*2 := by
  have hc := ((Cap.Outer.cutoff.1.differentiable (by simp) (F.Y i y)).hasFDerivAt.comp y
    ((F.Y_smooth i).differentiable (by simp) y).hasFDerivAt).fderiv
  rw [show fderiv ℝ (F.psi i) y = _ from hc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hb _) (F.tangent_bound i y) (norm_nonneg _) hB)

theorem coef_psi : Coef F.psi := by
  obtain ⟨B,hB,hb⟩ := Cap.Outer.cutoff_derivative
  have h₀ : 0 ≤ B*2 := by linarith
  refine ⟨F.psi_smooth,max 1 (B*2*discSize),zero_le_one.trans (le_max_left _ _),
    fun i => ⟨fun y => ?_,?_⟩⟩
  · rw [Real.norm_of_nonneg (F.psi_mem i y).1]
    exact (F.psi_mem i y).2.trans (le_max_left _ _)
  · exact (disc_two h₀ (fun y hy => F.psi_zero i hy)
      (F.psi_slope (zero_le_one.trans hB) hb i)).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem psi_core {i : ι} {y : X} (h : F.psi i y ≠ 0) : F.Y i y ∈ ball (0:Ambient) (3/4) := by
  rw [mem_ball_zero_iff]
  by_contra hn
  have hr : Cap.Outer.r₁ ≤ ‖F.Y i y‖ :=
    (show Cap.Outer.r₁ ≤ 3/4 from by norm_num [Cap.Outer.r₁]).trans (not_lt.mp hn)
  exact h ((Cap.Outer.cutoff.2.2 _).2.2 hr)

variable {F}

theorem Normal.half_q (A : F.Normal) : Half F.η A.q := by
  refine ⟨A.smooth,fun ℓ => ⟨‖ℓ 1‖*A.B,mul_nonneg (norm_nonneg _) A.nonneg,fun i => ?_⟩⟩
  have h := (A.weak i).scale (ℓ 1)
  have he : (fun y => ℓ (A.q i y)) = fun y => ℓ 1 * A.q i y := funext fun y => by
    conv_lhs => rw [← mul_one (A.q i y),← smul_eq_mul,map_smul,smul_eq_mul,mul_comm]
  rw [he,mul_assoc,Real.norm_eq_abs]
  exact h

/-- The outer part of the derivative of an ambient scalar. -/
theorem half_outer {a : ι → Ambient → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, H1real (fun x => (1 - ρ x) • classicalGradient (a i) x) ≤
      ENNReal.ofReal (B * F.η i)) :
    Half F.η (fun i y => (1 - F.psi i y) • fderiv ℝ (a i) (F.Y i y)) := by
  have hs (i : ι) : ContDiff ℝ ∞ (fun x => (1 - ρ x) • classicalGradient (a i) x) :=
    (contDiff_const.sub Cap.Outer.cutoff.1).smul ((contDiff_piLp 2).mpr fun j =>
      ((ha i).fderiv_right (by simp)).clm_apply contDiff_const)
  have hr := Half.restrict F.S (fun i y => (F.slope i y).trans (by norm_num)) hs F.nonneg hB h
  refine (hr.clm (ofGradient ℝ)).congr fun i y => ?_
  change _ = ofGradient ℝ ((1 - ρ (F.Y i y)) • classicalGradient (a i) (F.Y i y))
  rw [map_smul,ofGradient_eq]
  rfl

variable (A : F.Normal)
include A

theorem half_db_outer : Half F.η
    (fun i y => (1 - F.psi i y) • fderiv ℝ ((F.C i).b (F.w i)) (F.Y i y)) :=
  half_outer (fun i => b_smooth _ (F.r i) _) A.nonneg A.outer_b

theorem half_dtau_outer : Half F.η
    (fun i y => (1 - F.psi i y) • fderiv ℝ ((F.C i).tau (F.w i)) (F.Y i y)) :=
  half_outer (fun i => tau_smooth _ (F.r i) _) A.nonneg A.outer_tau

/-- The derivatives of the expansion and of the lapse agree in the core. -/
theorem core_fderiv (i : ι) {x : Ambient} (hx : x ∈ ball (0:Ambient) (3/4)) :
    fderiv ℝ ((F.C i).tau (F.w i)) x = fderiv ℝ ((F.C i).b (F.w i)) x := by
  have he : (F.C i).tau (F.w i) =ᶠ[𝓝 x] fun x => (F.C i).b (F.w i) x - 1 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) (A.core i)
  rw [he.fderiv_eq,fderiv_sub_const]

theorem cut_normal (i : ι) (y : X) :
    F.psi i y * (F.C i).normal (F.w i) (F.Y i y) ((F.C i).b (F.w i)) = F.psi i y * A.q i y := by
  rcases eq_or_ne (F.psi i y) 0 with h | h
  · rw [h,zero_mul,zero_mul]
  · rw [A.trace i y (F.psi_core h)]

/-- The normal derivative of the lapse. -/
theorem half_Nb : Half F.η
    (fun i y => (F.C i).normal (F.w i) (F.Y i y) ((F.C i).b (F.w i))) := by
  refine ((Half.mul F.coef_psi A.half_q).add
    (Half.apply' (half_db_outer A) F.coef_N)).congr fun i y => ?_
  rw [← cut_normal A]
  change _ = F.psi i y * _ + (1 - F.psi i y) * (F.C i).normal (F.w i) (F.Y i y) ((F.C i).b (F.w i))
  ring

/-- The normal derivative of the expansion. -/
theorem half_Ntau : Half F.η
    (fun i y => (F.C i).normal (F.w i) (F.Y i y) ((F.C i).tau (F.w i))) := by
  refine ((Half.mul F.coef_psi A.half_q).add
    (Half.apply' (half_dtau_outer A) F.coef_N)).congr fun i y => ?_
  have h : F.psi i y * (F.C i).normal (F.w i) (F.Y i y) ((F.C i).tau (F.w i)) =
      F.psi i y * A.q i y := by
    rw [← cut_normal A]
    rcases eq_or_ne (F.psi i y) 0 with h | h
    · rw [h,zero_mul,zero_mul]
    · rw [Slice.normal,core_fderiv A i (F.psi_core h)]
      rfl
  rw [← h]
  change _ = F.psi i y * _ + (1 - F.psi i y) * (F.C i).normal (F.w i) (F.Y i y)
    ((F.C i).tau (F.w i))
  ring

omit A in
theorem dP_b (i : ι) (y : X) : (F.C i).dP (F.w i) (F.Y i y) ((F.C i).b (F.w i)) =
    (F.C i).b (F.w i) (F.Y i y) • (F.C i).dlogb (F.w i) (F.Y i y) := by
  have hb := b_pos _ (F.r i) (F.w i) (F.Y i y)
  have hd := fderiv.log ((b_smooth _ (F.r i) (F.w i)).differentiable (by simp) (F.Y i y)) hb.ne'
  rw [Slice.dlogb,Slice.dP,Slice.dP,hd,ContinuousLinearMap.smul_comp,smul_smul,
    mul_inv_cancel₀ hb.ne',one_smul]

/-- The tangential derivative of the expansion. -/
theorem half_dPtau : Half F.η
    (fun i y => (F.C i).dP (F.w i) (F.Y i y) ((F.C i).tau (F.w i))) := by
  refine ((Half.smul (F.coef_psi.mul F.tame_b.coef) F.half_dlogb).add
    ((half_dtau_outer A).comp_op' F.coef_proj)).congr fun i y => ?_
  have h : F.psi i y • (F.C i).dP (F.w i) (F.Y i y) ((F.C i).tau (F.w i)) =
      (F.psi i y * (F.C i).b (F.w i) (F.Y i y)) • (F.C i).dlogb (F.w i) (F.Y i y) := by
    rcases eq_or_ne (F.psi i y) 0 with h | h
    · rw [h,zero_mul,zero_smul,zero_smul]
    · rw [mul_smul,← dP_b,Slice.dP,core_fderiv A i (F.psi_core h)]
      rfl
  rw [← h,ContinuousLinearMap.smul_comp]
  change _ = _ + (1 - F.psi i y) • (F.C i).dP (F.w i) (F.Y i y) ((F.C i).tau (F.w i))
  rw [← add_smul,add_sub_cancel,one_smul]

end Family
end Curvature.Optical.InitialCap
