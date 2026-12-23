import Curvature.Optical.Buffer.SlabInverse
import Curvature.Optical.Buffer.TargetCap

/-!
# A nearby phase in the target chart

For `st:sector:shift`. In the target chart the second label column `Y = ∂_zX_t` is tangent to the
section of ω, and `-g(Y,d_ωN[Γ̇(0)]) = b_ω`. The alignment with one isometry bounds the change of
`d_ωN[Γ̇]` along the arc, so for `θ = Γ(h)` the function `u_θ(t,X_t(p,y,z))` has z derivative
between `h/16` and `8h`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt roundAngle)
open AngularGeometry AngularGeometry.NormalSlab
open Dispersive (angularD)
open NormalData (Ψ)
open NormalizedPhase (AngularBasis label label_norm)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₁" => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))

namespace BufferSlab

variable {S Λ A : ℝ} (B : BufferSlab S Λ) {t : ℝ} (ht : t ∈ Icc 0 S)
include ht

/-- `g(N_ν,Z) = -b_ν d_xu_ν(Z)`. -/
theorem normal_slice (ν : Sphere) (x Z : Space) : B.slab.slice (t,x) (B.N (t,x) ν) Z =
    -(B.b (t,x) ν * fderiv ℝ (fun x => B.u (t,x,ν)) x Z) := by
  refine (PhaseSlab.normal_pair B.phase (p := (t,x)) ht Z).trans ?_
  rw [PhaseSlab.dx,mvfderiv,mfderiv_eq_fderiv]
  rfl

/-- `b_ν |d_xu_ν(Z)| ≤ |Z|`. -/
theorem phase_slope (ν : Sphere) (x Z : Space) :
    |B.b (t,x) ν * fderiv ℝ (fun x => B.u (t,x,ν)) x Z| ≤ B.slab.length (t,x) Z := by
  have h1 := (B.slab.riemannian t ht).abs_inner_le x (B.N (t,x) ν) Z
  have h2 : B.slab.length (t,x) (B.N (t,x) ν) = 1 := by
    have h3 := B.length_sq (p := (t,x)) ht (B.N (t,x) ν)
    rw [show B.slab.slice (t,x) (B.N (t,x) ν) (B.N (t,x) ν) = 1 from
      PhaseSlab.normal_unit B.phase (p := (t,x)) ht (mem_univ ν)] at h3
    exact (pow_eq_one_iff_of_nonneg (length_nonneg _ _ _) two_ne_zero).mp h3
  have h4 : |B.slab.slice (t,x) (B.N (t,x) ν) Z| ≤
      B.slab.length (t,x) (B.N (t,x) ν) * B.slab.length (t,x) Z := h1
  rwa [B.normal_slice ht,abs_neg,h2,one_mul] at h4

end BufferSlab

namespace BufferSlab.Charts

variable {S Λ A : ℝ} {B : BufferSlab S Λ} (hB : B.Charts A) {t : ℝ} (ht : t ∈ Icc 0 S)
    {θ : Sphere} (a : AngularBasis θ)
include hB ht

/-- `|d_xu_ν(Z)| ≤ A|Z|`. -/
theorem phase_fderiv_le (ν : Sphere) (x Z : Space) :
    |fderiv ℝ (fun x => B.u (t,x,ν)) x Z| ≤ A * B.slab.length (t,x) Z := by
  have hA := zero_lt_one.trans_le hB.one_le
  have h1 := B.phase_slope ht ν x Z
  have h2 := (hB.b_mem t ht x ν).1
  rw [abs_mul,abs_of_pos ((inv_pos.mpr hA).trans_le h2)] at h1
  exact (inv_mul_le_iff₀ hA).mp ((mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans h1)

/-- The chain rule for a phase in the chart at ω. -/
theorem chart_phase (ν : Sphere) (w e : ℝ × R₂) :
    fderiv ℝ (fun w => B.u (t,B.chart a (t,w),ν)) w e =
      fderiv ℝ (fun x => B.u (t,x,ν)) (B.chart a (t,w)) (spatialDeriv (B.chart a) (t,w) e) := by
  have hc := ((hB.chart_smooth a).spatial ht).differentiable (by simp) w
  have hu := ((hB.phase_smooth ht ν).differentiable (by simp)) (B.chart a (t,w))
  exact DFunLike.congr_fun (HasFDerivAt.comp (g := fun x => B.u (t,x,ν)) w hu.hasFDerivAt
    hc.hasFDerivAt).fderiv e

/-- The chart has speed at most A in the label coordinates. -/
theorem chart_speed (w e : ℝ × R₂) : B.slab.length (t,B.chart a (t,w))
    (spatialDeriv (B.chart a) (t,w) e) ≤ A * ‖label a e‖ := by
  have h := hB.inverse t ht θ (B.chart a (t,w)) (spatialDeriv (B.chart a) (t,w) e)
  rwa [hB.label_deriv a ht] at h

/-- The column `Y = ∂_zX_t` has length at most A, is orthogonal to `N_ω`, and its product with the
angular derivative of the normal in the direction of the second axis is `-b_ω`. -/
theorem column (w : ℝ × R₂) :
    let x := B.chart a (t,w)
    let Y := spatialDeriv (B.chart a) (t,w) (0,e₁)
    B.slab.length (t,x) Y ≤ A ∧ B.slab.slice (t,x) (B.N (t,x) θ) Y = 0 ∧
      B.slab.slice (t,x) (B.dN (t,x) θ (a 1)) Y = -B.b (t,x) θ := by
  intro x Y
  have h1 : B.slab.length (t,x) Y ≤ A := by
    refine (hB.chart_speed ht a w (0,e₁)).trans_eq ?_
    have h2 : ‖label a ((0:ℝ),e₁)‖ = ‖e₁‖ := norm_section a e₁
    rw [h2,PiLp.norm_single,norm_one,mul_one]
  have h2 : B.slab.slice (t,x) (B.N (t,x) θ) Y = 0 := by
    have h3 : (fun w => B.u (t,B.chart a (t,w),θ)) = Prod.fst := funext fun w => hB.u_chart a ht w
    have h4 := hB.chart_phase ht a θ w (0,e₁)
    rw [h3,fderiv_fst] at h4
    rw [B.normal_slice ht,← h4]
    exact neg_eq_zero.mpr (mul_zero _)
  refine ⟨h1,h2,?_⟩
  have h3 : fderiv ℝ (fun x => B.planar a (t,x) 1) x Y = 1 := by
    have hc := ((hB.chart_smooth a).spatial ht).differentiable (by simp) w
    have hp := ((contDiff_euclidean.mp (hB.planar_smooth ht a) 1).differentiable (by simp)) x
    have h4 := HasFDerivAt.comp (g := fun x => B.planar a (t,x) 1) w hp.hasFDerivAt hc.hasFDerivAt
    have h5 : (fun x => B.planar a (t,x) 1) ∘ (fun w => B.chart a (t,w)) =
        fun w : ℝ × R₂ => w.2 1 := funext fun w => by
      rw [Function.comp_apply,hB.planar_chart ht a]
    rw [h5] at h4
    have h6 : HasFDerivAt (fun w : ℝ × R₂ => w.2 1)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ R₂)) w :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ ℝ R₂)).hasFDerivAt
    refine (DFunLike.congr_fun (h4.unique h6) (0,e₁)).trans ?_
    change e₁ 1 = 1
    simp
  have h4 := PhaseSlab.grad_angular B.phase (p := (t,x)) ht (a 1)
  have h5 := component_pair B ht (f := fun _ : Unit => PhaseSlab.angularValue B.phase θ (a 1))
    () x Y
  have h6 : (fun x => PhaseSlab.angularValue B.phase θ (a 1) (t,x)) =
      fun x => B.planar a (t,x) 1 := funext fun x => (B.planar_apply a (t,x) 1).symm
  rw [h6,h3,h4] at h5
  simp only [map_add,map_neg,map_smul,add_apply,neg_apply,smul_apply,smul_eq_mul] at h5
  have h7 : B.slab.slice (t,x) (PhaseSlab.normal B.phase (t,x) θ) Y = 0 := h2
  rw [h7,mul_zero,add_zero] at h5
  have h8 : 0 < B.b (t,x) θ :=
    (inv_pos.mpr (zero_lt_one.trans_le hB.one_le)).trans_le (hB.b_mem t ht x θ).1
  have h9 : B.b (t,x) θ * (-((B.b (t,x) θ)⁻¹ * B.slab.slice (t,x) (B.dN (t,x) θ (a 1)) Y)) =
      B.b (t,x) θ := (congrArg (B.b (t,x) θ * ·) h5).trans (mul_one _)
  rw [mul_neg,mul_inv_cancel_left₀ h8.ne'] at h9
  linarith

end BufferSlab.Charts

namespace BufferInput

variable {S Λ I₀ C η R : ℝ} (Q : BufferInput S Λ 2 I₀ C η R) {θ ν : Sphere} (H : ShortPair θ ν)
    (hd : ‖θ.val - ν.val‖ ≤ BufferSlab.angleConst 2 Λ I₀ (3*R))
include Q hd

include H in
/-- The arc is shorter than `1/100`. -/
theorem arc_small : roundAngle θ ν < 1/100 := by
  obtain ⟨-,h1,-⟩ := H.short_subarc (left_mem_Icc.mpr H.angle.1.le) (right_mem_Icc.mpr H.angle.1.le)
  rw [H.arc_zero,H.arc_end,zero_sub,abs_neg,abs_of_pos H.angle.1] at h1
  have h2 := (Q.angle_conditions hd).1
  norm_num at h2
  nlinarith [Real.pi_lt_d2,Real.pi_pos]

variable {t : ℝ} (ht : t ∈ Icc 0 S) {a : AngularBasis θ} (ha : (a 1).val = arcDir θ ν)
include ht ha

/-- For `α = Γ(s)` one has `|b_α ∂_zu_α - s b_ω| ≤ s/10` in the target chart. -/
theorem arc_column {s : ℝ} (hs : s ∈ Icc 0 (roundAngle θ ν)) (w : ℝ × R₂) :
    |Q.b (t,Q.chart a (t,w)) (H.arc s) *
        fderiv ℝ (fun w => Q.u (t,Q.chart a (t,w),H.arc s)) w (0,e₁) -
      s * Q.b (t,Q.chart a (t,w)) θ| ≤ s/10 := by
  have hs1 : s < 1/100 := hs.2.trans_lt (Q.arc_small H hd)
  obtain ⟨h1,h2,h3⟩ := Q.charts.column ht a w
  rw [Q.charts.chart_phase ht a]
  generalize spatialDeriv (Q.chart a) (t,w) (0,e₁) = Y at h1 h2 h3 ⊢
  generalize Q.chart a (t,w) = x at h1 h2 h3 ⊢
  obtain ⟨V,hV,hN⟩ := Q.aligned.frame t ht x
  have hl (v : Space) : Q.slab.length (t,x) (V v) = ‖v‖ := by
    change √(Q.slab.slice (t,x) (V v) (V v)) = _
    rw [hV,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg v)]
  have hm (α : Sphere) (v : planeAt α) (hv : ‖v‖ = 1) :
      Q.slab.length (t,x) (Q.dN (t,x) α v - V v.val) ≤ 1/50 := by
    have h4 := le_mapNorm Q.slab (t,x) (Q.dN (t,x) α - V.comp (planeAt α).subtypeL) v
    rw [hv,mul_one] at h4
    exact h4.trans ((le_add_of_nonneg_left (length_nonneg _ _ _)).trans (hN α))
  obtain ⟨f,hf⟩ : ∃ f : ℝ → ℝ, f = fun r => Q.slab.slice (t,x) (Q.N (t,x) (H.arc r)) Y := ⟨_,rfl⟩
  have hdf (r : ℝ) : HasDerivAt f
      (Q.slab.slice (t,x) (Q.dN (t,x) (H.arc r) (H.basis r 0)) Y) r := by
    have h4 : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,Space) 1
        fun z : Space × Sphere => Q.N (t,x) z.2 :=
      ContMDiff.comp (g := fun α : Sphere => Q.N (t,x) α) (fun α =>
        (PhaseSlab.normal_smooth Q.phase (p := (t,x)) ht (mem_univ α)).of_le (by simp))
        contMDiff_snd
    have h5 := H.hasDeriv_along h4 (hasDerivAt_const r x)
    rw [map_zero,zero_add] at h5
    have h6 := ((Q.slab.slice (t,x)).flip Y).hasFDerivAt.comp_hasDerivAt r h5
    rw [hf]
    exact h6
  have hT (r : ℝ) (hr : 0 ≤ r) : ‖ShortPair.tangent θ ν r - arcDir θ ν‖ ≤ r := by
    have h4 := (convex_Icc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
      (fun s _ => (H.tangent_deriv s).hasDerivWithinAt) (fun s _ => by
        rw [norm_neg,norm_eq_of_mem_sphere]) (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr)
    rw [sub_zero,one_mul,Real.norm_of_nonneg hr] at h4
    rwa [show ShortPair.tangent θ ν 0 = arcDir θ ν by simp [ShortPair.tangent]] at h4
  have hb (r : ℝ) (hr : r ∈ Icc 0 s) :
      ‖Q.slab.slice (t,x) (Q.dN (t,x) (H.arc r) (H.basis r 0)) Y + Q.b (t,x) θ‖ ≤ 1/10 := by
    obtain ⟨v,hv⟩ : ∃ v, v = Q.dN (t,x) (H.arc r) (H.basis r 0) - Q.dN (t,x) θ (a 1) := ⟨_,rfl⟩
    have h4 : Q.slab.slice (t,x) (Q.dN (t,x) (H.arc r) (H.basis r 0)) Y + Q.b (t,x) θ =
        Q.slab.slice (t,x) v Y := by
      rw [hv,map_sub,sub_apply,h3,sub_neg_eq_add]
    have h5 : Q.slab.length (t,x) v ≤ 1/50 + r + 1/50 := by
      have h6 : v = (Q.dN (t,x) (H.arc r) (H.basis r 0) - V (H.basis r 0).val) +
          (V (ShortPair.tangent θ ν r - arcDir θ ν) + -(Q.dN (t,x) θ (a 1) - V (a 1).val)) := by
        rw [hv,H.basis_apply,ha,map_sub]
        change _ = _ - V (ShortPair.tangent θ ν r) + _
        abel
      have h7 : Q.slab.length (t,x) (-(Q.dN (t,x) θ (a 1) - V (a 1).val)) ≤ 1/50 := by
        have h8 := PhaseSlab.length_smul (D := Q.slab) (p := (t,x)) (-1)
          (Q.dN (t,x) θ (a 1) - V (a 1).val)
        rw [neg_one_smul,abs_neg,abs_one,one_mul] at h8
        exact h8.trans_le (hm θ (a 1) (a.orthonormal.1 1))
      rw [h6]
      refine (PhaseSlab.length_add_le (D := Q.slab) (p := (t,x)) ht _ _).trans ?_
      refine (add_le_add (hm (H.arc r) (H.basis r 0) ((H.basis r).orthonormal.1 0))
        ((PhaseSlab.length_add_le (D := Q.slab) (p := (t,x)) ht _ _).trans
          (add_le_add ((hl _).trans_le (hT r hr.1)) h7))).trans_eq ?_
      ring
    have h9 : |Q.slab.slice (t,x) v Y| ≤ Q.slab.length (t,x) v * Q.slab.length (t,x) Y :=
      (Q.slab.riemannian t ht).abs_inner_le x _ _
    rw [h4,Real.norm_eq_abs]
    have h10 := mul_le_mul h5 h1 (length_nonneg _ _ _) (by linarith [hr.1])
    linarith [hr.2]
  have h4 := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => f r + r * Q.b (t,x) θ) (fun r _ => ((hdf r).add
      ((hasDerivAt_id r).mul_const (Q.b (t,x) θ))).hasDerivWithinAt) (fun r hr => by
        rw [one_mul]
        exact hb r hr) (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  have h5 : f 0 = 0 := by
    rw [hf]
    change Q.slab.slice (t,x) (Q.N (t,x) (H.arc 0)) Y = 0
    rw [H.arc_zero]
    exact h2
  have h6 : f s = -(Q.b (t,x) (H.arc s) * fderiv ℝ (fun x => Q.u (t,x,H.arc s)) x Y) := by
    rw [hf]
    exact Q.normal_slice ht (H.arc s) x Y
  rw [h5,h6,zero_mul,zero_add,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_of_nonneg hs.1] at h4
  rw [← abs_neg]
  refine le_trans (le_of_eq (congrArg abs (by ring))) (h4.trans_eq (by ring))

/-- For `α = Γ(s)` the function `u_α(t,X_t(p,y,z))` has z derivative between `s/16` and `8s`, and p
derivative at most 4. -/
theorem arc_slopes {s : ℝ} (hs : s ∈ Icc 0 (roundAngle θ ν)) (w : ℝ × R₂) :
    (s/16 ≤ fderiv ℝ (fun w => Q.u (t,Q.chart a (t,w),H.arc s)) w (0,e₁) ∧
      fderiv ℝ (fun w => Q.u (t,Q.chart a (t,w),H.arc s)) w (0,e₁) ≤ 8*s) ∧
    |fderiv ℝ (fun w => Q.u (t,Q.chart a (t,w),H.arc s)) w (1,0)| ≤ 4 := by
  have h1 := abs_le.mp (Q.arc_column H hd ht ha hs w)
  obtain ⟨h2,h3⟩ := Q.charts.b_mem t ht (Q.chart a (t,w)) (H.arc s)
  obtain ⟨h4,h5⟩ := Q.charts.b_mem t ht (Q.chart a (t,w)) θ
  have h6 : |fderiv ℝ (fun w => Q.u (t,Q.chart a (t,w),H.arc s)) w (1,0)| ≤ 4 := by
    rw [Q.charts.chart_phase ht a]
    refine (Q.charts.phase_fderiv_le ht _ _ _).trans ?_
    have h7 := Q.charts.chart_speed ht a w (1,0)
    have h8 : ‖label a ((1:ℝ),(0:R₂))‖ = 1 := by
      have h9 := label_norm a ((1:ℝ),(0:R₂))
      rw [norm_zero,zero_pow two_ne_zero,add_zero] at h9
      exact (pow_left_inj₀ (norm_nonneg (label a ((1:ℝ),(0:R₂)))) zero_le_one two_ne_zero).mp h9
    rw [h8,mul_one] at h7
    linarith
  refine ⟨?_,h6⟩
  generalize fderiv ℝ (fun w => Q.u (t,Q.chart a (t,w),H.arc s)) w (0,e₁) = d at h1 ⊢
  generalize Q.b (t,Q.chart a (t,w)) (H.arc s) = β at h1 h2 h3
  generalize Q.b (t,Q.chart a (t,w)) θ = β' at h1 h4 h5
  have hs0 := hs.1
  have h7 : s * (1/2) ≤ s * β' := mul_le_mul_of_nonneg_left (by linarith) hs0
  have h8 : s * β' ≤ s * 2 := mul_le_mul_of_nonneg_left h5 hs0
  have h9 : 0 < β := by linarith
  have h10 : 0 ≤ d := by
    by_contra h11
    push Not at h11
    nlinarith [mul_neg_of_pos_of_neg h9 h11]
  have h11 : β * d ≤ 2 * d := mul_le_mul_of_nonneg_right h3 h10
  have h12 : 2⁻¹ * d ≤ β * d := mul_le_mul_of_nonneg_right h2 h10
  exact ⟨by linarith,by linarith⟩

end BufferInput
end Curvature.Optical.Buffer
