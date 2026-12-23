import Curvature.Optical.Buffer.TargetPhase

/-!
# One displacement in the target chart

Lemma `st:sector:shift`, the displacement. For `θ = Γ(h)` the point `X_t(v+r,y,Z)` on the level
`v+r` of `u_ω` with the same first label y and the same value of `u_θ` as `X_t(v,y,z)` is found by
inverting `u_θ` in the second label. Implicit differentiation bounds the derivatives of Z.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Exterior.ScaledPhase (germ_pair reindex)
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label label_norm)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₁" => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))

/-- The linear map `((p,y),z) ↦ (p,(y,z))`. -/
def splitLabel : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × R₂ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ (ℝ × ℝ) ℝ)).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst ℝ (ℝ × ℝ) ℝ)).smulRight
      (EuclideanSpace.single 0 1 : R₂) + (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight e₁)

theorem splitLabel_apply (p y z : ℝ) : splitLabel ((p,y),z) = (p,!₂[y,z]) := by
  refine Prod.ext rfl ?_
  change y • (EuclideanSpace.single 0 1 : R₂) + z • e₁ = !₂[y,z]
  ext i
  fin_cases i <;> simp

theorem splitLabel_axis : splitLabel ((0,0),1) = (0,e₁) := by
  refine Prod.ext rfl ?_
  change (0:ℝ) • (EuclideanSpace.single 0 1 : R₂) + (1:ℝ) • e₁ = e₁
  rw [zero_smul,zero_add,one_smul]

theorem splitLabel_level (c : ℝ) : splitLabel ((1,0),c) = (1,0) + c • (0,e₁) := by
  refine Prod.ext ?_ ?_
  · change (1:ℝ) = 1 + c * 0
    ring
  · change (0:ℝ) • (EuclideanSpace.single 0 1 : R₂) + c • e₁ = 0 + c • e₁
    rw [zero_smul]

namespace BufferSlab.Charts

variable {S Λ A : ℝ} {B : BufferSlab S Λ} (hB : B.Charts A) {θ : Sphere} (a : AngularBasis θ)
include hB

/-- The phase at a fixed angle is smooth on the slab up to the caps. -/
theorem phase_slab (ν : Sphere) : Slab.Smooth (Icc 0 S) fun p : ℝ × Space => B.u (p.1,p.2,ν) := by
  let b := PhaseSlab.planeBasis ν
  have h1 : (fun p : ℝ × Space => B.u (p.1,p.2,ν)) =
      (fun w => ((label b).symm w).1) ∘ fun p : ℝ × Space => Ψ B.u p.1 ν p.2 := funext fun p =>
    (congrArg Prod.fst (B.labels_eq b p)).symm
  rw [h1]
  exact fun z hz => ((hB.slices ν).smooth z hz).postcomp hz isOpen_univ (mem_univ _)
    (contDiff_fst.comp (label b).symm.contDiff).contDiffOn

/-- The target chart is smooth in the time and the three labels, up to the caps. -/
theorem targetChart_smooth : Slab.Smooth (Icc 0 S) fun q : ℝ × ((ℝ × ℝ) × ℝ) =>
    B.chart a (q.1,splitLabel q.2) := fun _ hq =>
  reindex (f := B.chart a) (a := fun q : ℝ × ((ℝ × ℝ) × ℝ) => (q.1,splitLabel q.2)) (I := Icc 0 S)
    (contDiff_fst.prodMk (splitLabel.contDiff.comp contDiff_snd)) (fun _ h => ⟨h.1,mem_univ _⟩)
    (hB.chart_smooth a _ ⟨hq.1,mem_univ _⟩)

theorem targetPhase_smooth (ν : Sphere) : Slab.Smooth (Icc 0 S) fun q : ℝ × ((ℝ × ℝ) × ℝ) =>
    B.u (q.1,B.chart a (q.1,splitLabel q.2),ν) := fun q hq =>
  Slab.Germ.substitute (f := fun p : ℝ × Space => B.u (p.1,p.2,ν))
    (hB.phase_slab ν (q.1,B.chart a (q.1,splitLabel q.2)) ⟨hq.1,mem_univ _⟩)
    (hB.targetChart_smooth a q hq) hq Subset.rfl

theorem targetPhase_fderiv {t : ℝ} (ht : t ∈ Icc 0 S) (ν : Sphere) (q e : (ℝ × ℝ) × ℝ) :
    fderiv ℝ (fun q => B.u (t,B.chart a (t,splitLabel q),ν)) q e =
      fderiv ℝ (fun w => B.u (t,B.chart a (t,w),ν)) (splitLabel q) (splitLabel e) := by
  have h1 : DifferentiableAt ℝ (fun w => B.u (t,B.chart a (t,w),ν)) (splitLabel q) :=
    (((hB.phase_smooth ht ν).comp ((hB.chart_smooth a).spatial ht)).differentiable (by simp)) _
  exact DFunLike.congr_fun (h1.hasFDerivAt.comp q splitLabel.hasFDerivAt).fderiv e

end BufferSlab.Charts

/-- The displacement of `st:sector:shift` for the target basis a, the angle α and the length h. It
is smooth in t, the level v, the labels y, z and r, up to the caps. -/
structure Displacement {S Λ : ℝ} (B : BufferSlab S Λ) {θ : Sphere} (a : AngularBasis θ)
    (α : Sphere) (h : ℝ) (Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop where
  smooth : Slab.Smooth (Icc 0 S) fun p : ℝ × (ℝ × ℝ × ℝ × ℝ) =>
    Z p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  start : ∀ t ∈ Icc 0 S, ∀ v y z, Z t v y z 0 = z
  level : ∀ t ∈ Icc 0 S, ∀ v y z r, B.u (t,B.targetChart a t (v+r) y (Z t v y z r),α) =
    B.u (t,B.targetChart a t v y z,α)
  rate : ∀ t ∈ Icc 0 S, ∀ v y z r, |deriv (fun r => Z t v y z r) r| ≤ 64/h
  slope : ∀ t ∈ Icc 0 S, ∀ v y z r, deriv (fun z => Z t v y z r) z ∈ Icc (1/128 : ℝ) 128
  speed : ∀ t ∈ Icc 0 S, ∀ v y z r, B.slab.length (t,B.targetChart a t (v+r) y (Z t v y z r))
    (deriv (fun r => B.targetChart a t (v+r) y (Z t v y z r)) r) ≤ 130/h
  close : ∀ t ∈ Icc 0 S, ∀ v y z, ∀ r ∈ Icc 0 (h^2), |Z t v y z r - z| ≤ 64*h

namespace Displacement

variable {S Λ : ℝ} {B : BufferSlab S Λ} {θ : Sphere} {a : AngularBasis θ} {α : Sphere} {h : ℝ}
    {Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (D : Displacement B a α h Z) {t : ℝ} (ht : t ∈ Icc 0 S)
include D ht

theorem contDiff : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => Z t q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  D.smooth.spatial ht

theorem rate_deriv (v y z r : ℝ) :
    HasDerivAt (fun r => Z t v y z r) (deriv (fun r => Z t v y z r) r) r :=
  (((D.contDiff ht).comp (f := fun r : ℝ => (v,y,z,r)) (by fun_prop)).differentiable
    (by simp) r).hasDerivAt

theorem slope_deriv (v y z r : ℝ) :
    HasDerivAt (fun z => Z t v y z r) (deriv (fun z => Z t v y z r) z) z :=
  (((D.contDiff ht).comp (f := fun z : ℝ => (v,y,z,r)) (by fun_prop)).differentiable
    (by simp) z).hasDerivAt

end Displacement

namespace BufferInput

variable {S Λ I₀ C η R : ℝ} (Q : BufferInput S Λ 2 I₀ C η R) {θ ν : Sphere} (H : ShortPair θ ν)
    (hd : ‖θ.val - ν.val‖ ≤ BufferSlab.angleConst 2 Λ I₀ (3*R)) {a : AngularBasis θ}
    (ha : (a 1).val = arcDir θ ν) {h : ℝ} (hh : h ∈ Ioc 0 (roundAngle θ ν))
include Q hd ha hh

/-- The derivatives of the nearby phase in the target labels. -/
theorem target_slopes {t : ℝ} (ht : t ∈ Icc 0 S) (q : (ℝ × ℝ) × ℝ) :
    (h/16 ≤ fderiv ℝ (fun q => Q.u (t,Q.chart a (t,splitLabel q),H.arc h)) q (0,1) ∧
      fderiv ℝ (fun q => Q.u (t,Q.chart a (t,splitLabel q),H.arc h)) q (0,1) ≤ 8*h) ∧
    |fderiv ℝ (fun q => Q.u (t,Q.chart a (t,splitLabel q),H.arc h)) q ((1,0),0)| ≤ 4 := by
  have h1 := Q.arc_slopes H hd ht ha (Ioc_subset_Icc_self hh) (splitLabel q)
  rw [Q.charts.targetPhase_fderiv a ht,Q.charts.targetPhase_fderiv a ht,
    show splitLabel (0,1) = (0,e₁) from splitLabel_axis,splitLabel_level,zero_smul,add_zero]
  exact h1

/-- **The displacement** of `st:sector:shift`. -/
theorem exists_displacement : ∃ Z, Displacement Q.toBufferSlab a (H.arc h) h Z := by
  have h0 := hh.1
  have h1 : h < 1/100 := hh.2.trans_lt (Q.arc_small H hd)
  obtain ⟨F,hF⟩ : ∃ F : ℝ × ((ℝ × ℝ) × ℝ) → ℝ,
    F = fun q => Q.u (q.1,Q.chart a (q.1,splitLabel q.2),H.arc h) := ⟨_,rfl⟩
  have hFs : Slab.Smooth (Icc 0 S) F := hF ▸ Q.charts.targetPhase_smooth a (H.arc h)
  have hFd (t : ℝ) (ht : t ∈ Icc 0 S) (q : (ℝ × ℝ) × ℝ) :
      (h/16 ≤ fderiv ℝ (fun q => F (t,q)) q (0,1) ∧ fderiv ℝ (fun q => F (t,q)) q (0,1) ≤ 8*h) ∧
      |fderiv ℝ (fun q => F (t,q)) q ((1,0),0)| ≤ 4 := by
    rw [hF]
    exact Q.target_slopes H hd ha hh ht q
  have hFt (t p y z : ℝ) : F (t,((p,y),z)) = Q.u (t,Q.targetChart a t p y z,H.arc h) := by
    rw [hF,BufferSlab.targetChart,← splitLabel_apply]
  obtain ⟨σ,hσ,hl,hr⟩ := slab_global_inverse hFs (c := h/16) (by linarith)
    fun t ht q => (hFd t ht q).1.1
  obtain ⟨Z,hZ⟩ : ∃ Z : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
    Z = fun t v y z r => σ (t,((v+r,y),F (t,((v,y),z)))) := ⟨_,rfl⟩
  have hs : Slab.Smooth (Icc 0 S) fun p : ℝ × (ℝ × ℝ × ℝ × ℝ) =>
      Z p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := fun p hp => by
    have h2 : Slab.Germ (Icc 0 S) (fun p : ℝ × (ℝ × ℝ × ℝ × ℝ) =>
        F (p.1,((p.2.1,p.2.2.1),p.2.2.2.1))) p :=
      reindex (f := F) (a := fun p : ℝ × (ℝ × ℝ × ℝ × ℝ) => (p.1,((p.2.1,p.2.2.1),p.2.2.2.1)))
        (by fun_prop) (fun _ h => ⟨h.1,mem_univ _⟩) (hFs _ ⟨hp.1,mem_univ _⟩)
    have h3 : Slab.Germ (Icc 0 S) (fun p : ℝ × (ℝ × ℝ × ℝ × ℝ) =>
        ((p.2.1 + p.2.2.2.2 : ℝ),p.2.2.1)) p :=
      ⟨univ,_,isOpen_univ,mem_univ _,ContDiff.contDiffOn (by fun_prop),.rfl⟩
    rw [hZ]
    exact (hσ (p.1,((p.2.1 + p.2.2.2.2,p.2.2.1),F (p.1,((p.2.1,p.2.2.1),p.2.2.2.1))))
      ⟨hp.1,mem_univ _⟩).substitute (germ_pair h3 h2) hp Subset.rfl
  have hZF (t : ℝ) (ht : t ∈ Icc 0 S) (v y z r : ℝ) :
      F (t,((v+r,y),Z t v y z r)) = F (t,((v,y),z)) := by
    rw [hZ]
    exact hr t ht _ _
  have hFc (t : ℝ) (ht : t ∈ Icc 0 S) (q : (ℝ × ℝ) × ℝ) :
      HasFDerivAt (fun q => F (t,q)) (fderiv ℝ (fun q => F (t,q)) q) q :=
    ((hFs.spatial ht).differentiable (by simp) q).hasFDerivAt
  have hsplit (L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ) (c d : ℝ) :
      L ((c,0),d) = c * L ((1,0),0) + d * L (0,1) := by
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add]
    congr 1
    simp
  have hZt (t : ℝ) (ht : t ∈ Icc 0 S) : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ =>
      Z t q.1 q.2.1 q.2.2.1 q.2.2.2 := hs.spatial ht
  have hZr (t : ℝ) (ht : t ∈ Icc 0 S) (v y z r : ℝ) :
      HasDerivAt (fun r => Z t v y z r) (deriv (fun r => Z t v y z r) r) r :=
    (((hZt t ht).comp (f := fun r : ℝ => (v,y,z,r)) (by fun_prop)).differentiable
      (by simp) r).hasDerivAt
  have hZz (t : ℝ) (ht : t ∈ Icc 0 S) (v y z r : ℝ) :
      HasDerivAt (fun z => Z t v y z r) (deriv (fun z => Z t v y z r) z) z :=
    (((hZt t ht).comp (f := fun z : ℝ => (v,y,z,r)) (by fun_prop)).differentiable
      (by simp) z).hasDerivAt
  have hstart (t : ℝ) (ht : t ∈ Icc 0 S) (v y z : ℝ) : Z t v y z 0 = z := by
    rw [hZ]
    simp only [add_zero]
    exact hl t ht _ _
  have hpath (t : ℝ) (ht : t ∈ Icc 0 S) (v y z r : ℝ) :
      HasDerivAt (fun r => ((v+r,y),Z t v y z r)) ((1,0),deriv (fun r => Z t v y z r) r) r :=
    (((hasDerivAt_id r).const_add v).prodMk (hasDerivAt_const r y)).prodMk (hZr t ht v y z r)
  have hrate (t : ℝ) (ht : t ∈ Icc 0 S) (v y z r : ℝ) :
      |deriv (fun r => Z t v y z r) r| ≤ 64/h := by
    have h2 := (hFc t ht ((v+r,y),Z t v y z r)).comp_hasDerivAt r (hpath t ht v y z r)
    rw [show (fun q => F (t,q)) ∘ (fun r => ((v+r,y),Z t v y z r)) = fun _ => F (t,((v,y),z)) from
      funext fun r => hZF t ht v y z r] at h2
    have h3 := h2.unique (hasDerivAt_const r _)
    rw [hsplit,one_mul] at h3
    obtain ⟨⟨h4,-⟩,h5⟩ := hFd t ht ((v+r,y),Z t v y z r)
    have h6 : |deriv (fun r => Z t v y z r) r| * (h/16) ≤ 4 := by
      refine (mul_le_mul_of_nonneg_left (h4.trans (le_abs_self _)) (abs_nonneg _)).trans ?_
      rw [← abs_mul,eq_neg_of_add_eq_zero_right h3,abs_neg]
      exact h5
    rw [le_div_iff₀ h0]
    linarith
  refine ⟨Z,hs,hstart,fun t ht v y z r => ?_,hrate,fun t ht v y z r => ?_,fun t ht v y z r => ?_,
    fun t ht v y z r hr' => ?_⟩
  · rw [← hFt,← hFt]
    exact hZF t ht v y z r
  · have h2 := (hFc t ht ((v+r,y),Z t v y z r)).comp_hasDerivAt z
      ((hasDerivAt_const z (v+r,y)).prodMk (hZz t ht v y z r))
    rw [show (fun q => F (t,q)) ∘ (fun z => ((v+r,y),Z t v y z r)) = fun z => F (t,((v,y),z)) from
      funext fun z => hZF t ht v y z r] at h2
    have h3 := h2.unique ((hFc t ht ((v,y),z)).comp_hasDerivAt z
      ((hasDerivAt_const z (v,y)).prodMk (hasDerivAt_id z)))
    rw [show ((0 : ℝ × ℝ),deriv (fun z => Z t v y z r) z) =
      ((0,0),deriv (fun z => Z t v y z r) z) from rfl,hsplit,zero_mul,zero_add] at h3
    obtain ⟨⟨h4,h5⟩,-⟩ := hFd t ht ((v+r,y),Z t v y z r)
    obtain ⟨⟨h6,h7⟩,-⟩ := hFd t ht ((v,y),z)
    have h8 : fderiv ℝ (fun q => F (t,q)) ((v,y),z) (0,id 1) =
      fderiv ℝ (fun q => F (t,q)) ((v,y),z) (0,1) := rfl
    generalize deriv (fun z => Z t v y z r) z = ξ at h3 ⊢
    generalize fderiv ℝ (fun q => F (t,q)) ((v+r,y),Z t v y z r) (0,1) = d at h3 h4 h5
    have h9 : ξ * d = fderiv ℝ (fun q => F (t,q)) ((v,y),z) (0,1) := h3
    rw [← h9] at h6 h7
    have hd0 : 0 < d := by linarith
    have hξ : 0 < ξ := by
      by_contra h10
      push Not at h10
      nlinarith
    exact ⟨by nlinarith,by nlinarith⟩
  · have h2 := (((Q.charts.chart_smooth a).spatial ht).differentiable (by simp)
      (splitLabel ((v+r,y),Z t v y z r))).hasFDerivAt.comp_hasDerivAt r
        (splitLabel.hasFDerivAt.comp_hasDerivAt r (hpath t ht v y z r))
    have h3 : (fun r => Q.targetChart a t (v+r) y (Z t v y z r)) =
        (fun w => Q.chart a (t,w)) ∘ splitLabel ∘ fun r => ((v+r,y),Z t v y z r) :=
      funext fun r => by
        rw [Function.comp_apply,Function.comp_apply,splitLabel_apply]
        rfl
    rw [h3,h2.deriv]
    have h4 := Q.charts.chart_speed ht a (splitLabel ((v+r,y),Z t v y z r))
      (splitLabel ((1,0),deriv (fun r => Z t v y z r) r))
    have h5 : ‖label a (splitLabel ((1,0),deriv (fun r => Z t v y z r) r))‖ ≤ 1 + 64/h := by
      refine (label_le a _).trans ?_
      rw [splitLabel_level]
      change |1 + _ * (0:ℝ)| + ‖(0:R₂) + deriv (fun r => Z t v y z r) r • e₁‖ ≤ _
      rw [mul_zero,add_zero,abs_one,zero_add,norm_smul,PiLp.norm_single,norm_one,mul_one,
        Real.norm_eq_abs]
      linarith [hrate t ht v y z r]
    have h6 : Q.targetChart a t (v+r) y (Z t v y z r) =
        Q.chart a (t,splitLabel ((v+r,y),Z t v y z r)) := by
      rw [splitLabel_apply]
      rfl
    rw [h6]
    refine h4.trans ((mul_le_mul_of_nonneg_left h5 zero_le_two).trans ?_)
    have h7 : 1 ≤ 1/h := by
      rw [le_div_iff₀ h0]
      linarith
    have h8 : 64/h = 64*(1/h) := by ring
    have h9 : 130/h = 130*(1/h) := by ring
    rw [h8,h9]
    linarith
  · have h2 := (convex_Icc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 64/h)
      (fun r _ => (hZr t ht v y z r).hasDerivWithinAt) (fun r _ => hrate t ht v y z r)
      (left_mem_Icc.mpr hr'.1) (right_mem_Icc.mpr hr'.1)
    rw [hstart t ht,sub_zero,Real.norm_eq_abs,Real.norm_of_nonneg hr'.1] at h2
    refine h2.trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ h0]
    nlinarith [hr'.2]

end BufferInput
end Curvature.Optical.Buffer
