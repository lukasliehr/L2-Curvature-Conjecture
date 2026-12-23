import Curvature.Exterior.Phase
import Curvature.Exterior.ProductNorms
import Curvature.Optical.Buffer.AntipodalPhase
import Curvature.Optical.Buffer.MixedAngular
import Curvature.Strategy.Provisional.Exterior
import Curvature.Strategy.Selected.CurvatureJets
import Curvature.Strategy.Selected.OrderedJets

/-!
# Exterior data from the coefficient and phase estimates

For `st:fd152-4:reference-exterior`. On a normal prefix the coefficient theorem bounds the metric,
the lapse, the second form and the curvature on the annuli `R ≤ |x| ≤ 2R`. The increasing phases
`u₋` and `-u₊(t,x,-ω)` have the cap `x·ω` outside a ball, so the phase proposition bounds the
momenta. Ordered arrays of order `l` cost at most `3^{l/2} ≤ 9`, which gives one constant `18C`.
-/

open Filter Module Set
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Strategy.Selected

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Exterior (radius radius_pos enlargedEnvelope PhaseInput)
open Exterior.Coefficients (Witness)
open Extension.Classical (classicalPartial)
open Initial.Cap (ordered ordered_zero)
open Initial.SignedChart (argument argument_plus argument_minus)
open Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab)
open Optical.NormalData (Family Sign plus minus)
open Provisional (annulus entries metricEntries secondEntries column jet jets curvatureLength
  curvatureGradient)
open Weighted (degree)

variable {S Λ : ℝ} (T : TransportedDatum S)

/-- The increasing phases `u₋` and `-u₊(t,x,-ω)`, whose caps are `x·ω` outside a ball. -/
def rising (σ : Sign) : Family := fun q => -T.v σ (q.1,q.2.1) (-argument σ q.2.2)

/-- The normal product with the increasing phase `-v_σ`. -/
def buffer (σ : Sign) (hΛ : 1 ≤ Λ) (hl : ∀ t ∈ Icc 0 S, ∀ x, T.slab.n (t,x) ∈ Icc (1/2:ℝ) 1)
    (hc : ∀ t ∈ Icc 0 S, ∀ x v : Space,
      Λ⁻¹ * ‖v‖^2 ≤ T.slab.h t x v v ∧ T.slab.h t x v v ≤ Λ * ‖v‖^2) : BufferSlab S Λ where
  pos := T.pos
  slab := T.slab
  phase := T.phase σ
  S_le := T.le_one
  one_le_Λ := hΛ
  vacuum := T.vacuum
  maximal := T.maximal
  lapse := hl
  lower t ht x v := (hc t ht x v).1
  upper t ht x v := (hc t ht x v).2

/-- The increasing phases are inputs of the exterior phase estimates. -/
theorem rising_input (σ : Sign) (hΛ : 1 ≤ Λ)
    (hl : ∀ t ∈ Icc 0 S, ∀ x, T.slab.n (t,x) ∈ Icc (1/2:ℝ) 1)
    (hc : ∀ t ∈ Icc 0 S, ∀ x v : Space,
      Λ⁻¹ * ‖v‖^2 ≤ T.slab.h t x v v ∧ T.slab.h t x v v ≤ Λ * ‖v‖^2) (e : ℕ → ℝ) {R₀ : ℝ}
    (hR : 1 ≤ R₀) (ha : ∀ x : Space, R₀ < ‖x‖ → ∀ w : Sphere, rising T σ (0,x,w) = ⟪x,w.val⟫) :
    PhaseInput (T.slab.cartesian e) R₀ (rising T σ) := by
  let B := buffer T σ hΛ hl hc
  refine ⟨hR,?_,fun t ht x w => B.momentum_ne_zero ht x (-argument σ w),
    fun t ht x w => B.u_equation e ht x (-argument σ w),ha⟩
  rcases Optical.NormalData.signs σ with rfl | rfl
  · have he : rising T plus = fun q => B.u (q.1,q.2.1,-q.2.2) := funext fun q =>
      congrArg (fun w => -T.v plus (q.1,q.2.1) (-w)) (argument_plus q.2.2)
    rw [he]
    exact Optical.NormalData.param_iff_angles.mpr
      (Optical.NormalData.param_iff_angles.mp B.u_smooth).antipode
  · have he : rising T minus = B.u := funext fun q =>
      congrArg (fun w => -T.v minus (q.1,q.2.1) w)
        ((congrArg Neg.neg (argument_minus q.2.2)).trans (neg_neg _))
    rw [he]
    exact B.u_smooth

theorem double_argument (σ : Sign) (θ : Sphere) : -argument σ (-argument σ θ) = θ := by
  rcases Optical.NormalData.signs σ with rfl | rfl
  · rw [argument_plus,argument_plus,neg_neg]
  · rw [argument_minus,argument_minus,neg_neg,neg_neg]

theorem sign_smul (σ : Sign) (θ : Sphere) : σ.val • θ.val = -(-argument σ θ).val := by
  rcases Optical.NormalData.signs σ with rfl | rfl
  · rw [argument_plus]
    exact (one_smul ℝ θ.val).trans (neg_neg θ.val).symm
  · rw [argument_minus,neg_neg]
    exact neg_one_smul ℝ θ.val

/-- The momentum `p_σ(ω)` is the negative momentum of the increasing phase at the angle `∓ω`. -/
theorem column_rising (σ : Sign) (θ : Sphere) (t : ℝ) (y : Space) :
    column T σ θ t y =
      -Optical.NormalData.momentum (rising T σ) t y (-argument σ θ) := by
  refine ext_inner_right ℝ fun w => ?_
  rw [← Provisional.column_inner,inner_neg_left,Optical.NormalData.momentum,
    Optical.NormalData.column_apply]
  change _ = -(fderiv ℝ (fun x => -T.v σ (t,x) (-argument σ (-argument σ θ))) y w)
  rw [double_argument,fderiv_fun_neg,neg_apply,neg_neg]
  rfl

/-- The array of a matrix has its Frobenius length. -/
def arrayL : Einstein.Mat 3 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) where
  toLinearMap := Extension.Classical.entries.symm.toLinearMap
  norm_map' A := by
    change ‖Extension.Classical.entries.symm A‖ = ‖A‖
    rw [Matrix.frobenius_norm_def,EuclideanSpace.norm_eq,Real.sqrt_eq_rpow,Fintype.sum_prod_type]
    simp only [Real.rpow_two]
    rfl

theorem arrayL_coef (F : Chart.Form Space) : arrayL (Optical.Buffer.coefMatrix F) = entries F := rfl

/-- The constant `C`, enlarged once for the finite derivative lists. -/
def annulusCost (B Cq : ℕ → ℝ) : ℝ := 9 * max (max (B 4) (max (B 0) (B 1))) (Cq 4)

private theorem scaled_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R A : ℝ}
    (hR : 1 ≤ R) (hA : 0 ≤ A) {U : Set Space} {m : ℕ} {f : Space → E}
    (h : Exterior.scaledNorm R U m f ≤ ENNReal.ofReal A) {x : Space} (hx : x ∈ U)
    {γ : Weighted.Index} (hγ : degree γ ≤ m) :
    (1 ≤ degree γ → ‖classicalPartial γ f x‖ ≤ R⁻¹ * A) ∧ ‖classicalPartial γ f x‖ ≤ A := by
  have h₁ := partial_le (zero_lt_one.trans_le hR) hA h hx hγ
  have h₀ := norm_nonneg (classicalPartial γ f x)
  refine ⟨fun hl => ?_,(le_mul_of_one_le_left h₀ (one_le_pow₀ hR)).trans h₁⟩
  rw [← div_eq_inv_mul,le_div_iff₀' (zero_lt_one.trans_le hR)]
  exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hR (by omega)) h₀).trans h₁

private theorem neg_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) :
    ‖(-ContinuousLinearMap.id ℝ F) v‖ ≤ ‖v‖ := (norm_neg v).le

private theorem order_cost {l : ℕ} (hl : l ≤ 4) : √((3:ℝ)^l) ≤ 9 := by
  have h : √((3:ℝ)^4) = 9 := by
    rw [show (3:ℝ)^4 = 9^2 by norm_num,Real.sqrt_sq (by norm_num)]
  exact (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hl)).trans_eq h

variable {T} {p : Exterior.Parameters} {e : ℕ → ℝ} {η ηb ηp R₀ : ℝ} {jb jp j : ℕ} {B Cq : ℕ → ℝ}

/-- The two exterior estimates on the annulus `R ≤ |x| ≤ 2R`, `R = 2^j ≥ R_p`, with
`E_j = e_j + m²R^{-1/2}` and the constant `18C`. -/
theorem annulus_bounds (hd : Exterior.Prefix p η (T.slab.cartesian e)) (W : Witness p jb ηb B)
    (hb : η ≤ ηb) (Q : Exterior.Phase.Conclusion p R₀ jp ηp Cq) (hq : 0 ≤ Cq 4) (hp : η ≤ ηp)
    (hr : radius jb ≤ radius jp) (hu : ∀ σ, PhaseInput (T.slab.cartesian e) R₀ (rising T σ))
    (hj : jp ≤ j) {t : ℝ} (ht : t ∈ Icc 0 S) {x : Space} (hx : x ∈ annulus j) (σ : Sign)
    (θ : Sphere) :
    ‖metricEntries T t x - entries (innerSL ℝ)‖ + ‖column T σ θ t x - σ.val • θ.val‖ ≤
        18 * annulusCost B Cq * radius j ^ (-(1/2:ℝ)) * enlargedEnvelope η e j ∧
      jets T σ θ t x 4 3 + curvatureLength T t x + curvatureGradient T t x ≤
        18 * annulusCost B Cq * radius j ^ (-(3/2:ℝ)) * enlargedEnvelope η e j := by
  let f := T.slab.cartesian e
  let R := radius j
  let E := enlargedEnvelope η e j
  let N := max (max (B 4) (max (B 0) (B 1))) (Cq 4)
  let r := R ^ (-(1/2:ℝ))
  let a := N * (r * E)
  let Z := R⁻¹ * a
  have hR₁ : 1 ≤ R := Exterior.PhaseScales.one_le_radius j
  have hR₀ : 0 < R := radius_pos j
  have hN₄ : B 4 ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN₀ : B 0 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hN₁ : B 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hNq : Cq 4 ≤ N := le_max_right _ _
  have hN : 0 < N := (W.positive 4).trans_le hN₄
  have he₀ : 0 ≤ e j := hd.input.nonneg j
  have hE₀ : 0 ≤ E := Exterior.enlargedEnvelope_nonneg hd.input.nonneg j
  have heE : e j ≤ E := le_add_of_nonneg_right (by positivity)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hR₀.le _
  have ha : 0 ≤ a := mul_nonneg hN.le (mul_nonneg hr₀ hE₀)
  have hZ : 0 ≤ Z := mul_nonneg (inv_nonneg.mpr hR₀.le) ha
  have hrZ : N * (R ^ (-(3/2:ℝ)) * E) = Z := by
    have h : R ^ (-(3/2:ℝ)) = R⁻¹ * r := by
      rw [← Real.rpow_neg_one,← Real.rpow_add hR₀]
      norm_num
    rw [h]
    ring
  have hZa : Z ≤ a := mul_le_of_le_one_left ha (inv_le_one_of_one_le₀ hR₁)
  have hlow {b c d : ℝ} (hb : b ≤ N) (hb₀ : 0 ≤ b) (hc : c ≤ -(3/2)) (hd₀ : 0 ≤ d) (hdE : d ≤ E) :
      b * R ^ c * d ≤ Z := by
    rw [← hrZ,mul_assoc]
    exact mul_le_mul hb (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hR₁ hc) hdE hd₀
      (Real.rpow_nonneg hR₀.le _)) (mul_nonneg (Real.rpow_nonneg hR₀.le _) hd₀) hN.le
  have hx' : x ∈ Exterior.annulus R := ⟨hx.1,hx.2.trans_eq (pow_succ' (2:ℝ) j)⟩
  have hjb : radius jb ≤ radius j := hr.trans (pow_le_pow_right₀ one_le_two hj)
  have h₄ := (W.annular hd hb hjb 4).1
  have hB : ENNReal.ofReal (B 4 * f.enlarged η j) ≤ ENNReal.ofReal a := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Exterior.PhaseScales.enlarged_eq f η j]
    exact mul_le_mul_of_nonneg_right hN₄ (mul_nonneg hr₀ hE₀)
  have hg : Exterior.scaledNorm R (Exterior.annulus R) 4 (f.spatial t - 1) ≤ ENNReal.ofReal a :=
    (le_self_add.trans (h₄.forms t ht)).trans hB
  have hn : Exterior.scaledNorm R (Exterior.annulus R) 4 (1 - f.lapse t) ≤ ENNReal.ofReal a :=
    ((h₄.lapse t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Exterior.PhaseScales.lapse_le hd.input j) (W.positive 4).le))).trans hB
  have hk : Exterior.scaledNorm R (Exterior.annulus R) 4 (f.k t) ≤ ENNReal.ofReal Z := by
    have h := (le_add_self.trans (h₄.forms t ht)).trans hB
    rw [show a = R * Z from (mul_inv_cancel_left₀ hR₀.ne' a).symm,ENNReal.ofReal_mul hR₀.le] at h
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hR₀).ne' ENNReal.ofReal_ne_top).mp h
  have hP := cartesian_patch e T.vacuum ht
  have sg : ContDiff ℝ ∞ (f.spatial t - 1) :=
    (contDiffOn_univ.mp hP.smooth_metric).sub contDiff_const
  have sk : ContDiff ℝ ∞ (f.k t) := contDiffOn_univ.mp hP.smooth_second
  have hl : f.lapse t = fun y => T.slab.n (t,y) := funext fun y => T.slab.cartesian_lapse e t y
  have sn : ContDiff ℝ ∞ (1 - f.lapse t) := by
    rw [hl]
    exact contDiff_const.sub (contMDiff_iff_contDiff.mp
      (ReferenceLapse.NormalEquation.smooth_lapse (D := T.slab) ht))
  let w := -argument σ θ
  let m : Space → Space := fun y =>
    Exterior.Phase.momentum (Exterior.Phase.original hd.input (hu σ)) t (y,w)
  have sm := Exterior.Phase.smooth_momentum (Exterior.Phase.original hd.input (hu σ)) ht
  have sm' : ContDiff ℝ ∞ m := contMDiff_iff_contDiff.mp
    (sm.comp (contMDiff_id.prodMk contMDiff_const))
  have eg : metricEntries T t = fun y => arrayL.toContinuousLinearMap ((f.spatial t - 1) y) +
      entries (innerSL ℝ) := funext fun y => by
    have h₁ : arrayL (1 : Einstein.Mat 3) = entries (innerSL ℝ) := by
      refine PiLp.ext fun q => ?_
      rw [Provisional.entries_identity]
      exact Matrix.one_apply
    have h₂ : arrayL (f.spatial t y) = metricEntries T t y :=
      congrArg arrayL (T.slab.cartesian_spatial e ht y)
    change _ = arrayL (f.spatial t y - 1) + _
    rw [map_sub,h₁,h₂,sub_add_cancel]
  have en : (fun y => T.slab.n (t,y)) = fun y =>
      (-ContinuousLinearMap.id ℝ ℝ) ((1 - f.lapse t) y) + 1 := funext fun y => by
    rw [hl]
    change _ = -(1 - T.slab.n (t,y)) + 1
    ring
  have ek : secondEntries T t = fun y => arrayL.toContinuousLinearMap (f.k t y) + 0 :=
    funext fun y => ((add_zero _).trans (congrArg arrayL (cartesian_k e T.vacuum ht y))).symm
  have ep : column T σ θ t = fun y => (-ContinuousLinearMap.id ℝ Space) (m y) + σ.val • θ.val :=
    funext fun y => by
      rw [column_rising,sign_smul]
      change _ = -(Optical.NormalData.momentum (rising T σ) t y w - w.val) + -w.val
      abel
  have hm (γ : Weighted.Index) (hγ : degree γ ≤ 4) : ‖classicalPartial γ m x‖ ≤ Z := by
    have h₇ : 7 * radius j / 8 ≤ ‖x‖ := by linarith [hx'.1,radius_pos j]
    have h₉ : ‖x‖ ≤ 9 * radius j / 4 := by linarith [hx'.2,radius_pos j]
    have h := (((Q hd hp (hu σ) j (pow_le_pow_right₀ one_le_two hj)).1 4 (by norm_num)).bounds
      t ht x h₇ h₉ w (Optical.PhaseSlab.planeBasis w) γ 0 hγ).2
    rw [Optical.Buffer.mixed_cartesian isOpen_univ
      (Exterior.RoundJets.lift_smooth sm.contMDiffOn) (mem_univ x)] at h
    exact h.trans (hlow hNq hq (by linarith [Nat.cast_nonneg (α := ℝ) (degree γ)]) hE₀ le_rfl)
  have mul9 {l : ℕ} (h₂ : l ≤ 4) : √((3:ℝ)^l) * Z ≤ 9 * Z :=
    mul_le_mul_of_nonneg_right (order_cost h₂) hZ
  have g_le {l : ℕ} (h₁ : 1 ≤ l) (h₂ : l ≤ 4) : ‖ordered l (metricEntries T t) x‖ ≤ 9 * Z := by
    rw [eg]
    exact (ordered_affine sg (fun v => (arrayL.norm_map v).le) (.inl h₁) hZ fun γ hγ =>
      (scaled_partial hR₁ ha hg hx' (hγ.le.trans h₂)).1 (hγ.symm ▸ h₁)).trans (mul9 h₂)
  have n_le {l : ℕ} (h₁ : 1 ≤ l) (h₂ : l ≤ 4) :
      ‖ordered l (fun y => T.slab.n (t,y)) x‖ ≤ 9 * Z := by
    rw [en]
    exact (ordered_affine sn neg_le (.inl h₁) hZ fun γ hγ =>
      (scaled_partial hR₁ ha hn hx' (hγ.le.trans h₂)).1 (hγ.symm ▸ h₁)).trans (mul9 h₂)
  have p_le {l : ℕ} (h₁ : 1 ≤ l) (h₂ : l ≤ 4) : ‖ordered l (column T σ θ t) x‖ ≤ 9 * Z := by
    rw [ep]
    exact (ordered_affine sm' neg_le (.inl h₁) hZ fun γ hγ => hm γ (hγ.le.trans h₂)).trans (mul9 h₂)
  have k_le {l : ℕ} (h₂ : l ≤ 4) : ‖ordered l (secondEntries T t) x‖ ≤ 9 * Z := by
    rw [ek]
    exact (ordered_affine sk (fun v => (arrayL.norm_map v).le) (.inr rfl) hZ fun γ hγ =>
      (scaled_partial hR₁ hZ hk hx' (hγ.le.trans h₂)).2).trans (mul9 h₂)
  constructor
  · have h₁ : ‖metricEntries T t x - entries (innerSL ℝ)‖ ≤ a := by
      rw [eg]
      change ‖arrayL ((f.spatial t - 1) x) + _ - _‖ ≤ a
      rw [add_sub_cancel_right,arrayL.norm_map]
      have h := (scaled_partial hR₁ ha hg hx' (γ := 0) (by simp [degree])).2
      rwa [show classicalPartial 0 (f.spatial t - 1) x = (f.spatial t - 1) x by
        simp [classicalPartial,Sobolev.directional]] at h
    have h₂ : ‖column T σ θ t x - σ.val • θ.val‖ ≤ Z := by
      rw [ep]
      change ‖-m x + _ - _‖ ≤ Z
      rw [add_sub_cancel_right,norm_neg]
      have h := hm 0 (by simp [degree])
      rwa [show classicalPartial 0 m x = m x by
        simp [classicalPartial,Sobolev.directional]] at h
    have h₃ : 18 * annulusCost B Cq * radius j ^ (-(1/2:ℝ)) * enlargedEnvelope η e j = 162 * a := by
      change 18 * (9 * N) * r * E = 162 * (N * (r * E))
      ring
    rw [h₃]
    linarith
  · have h₁ : ∑ l ∈ Finset.Icc 1 4, jet T σ θ t x l ≤ ∑ l ∈ Finset.Icc 1 4, 27 * Z :=
      Finset.sum_le_sum fun l hl => by
        obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hl
        unfold jet
        linarith [g_le h₁ h₂,n_le h₁ h₂,p_le h₁ h₂]
    have h₂ : ∑ l ∈ Finset.range (3+1), ‖ordered l (secondEntries T t) x‖ ≤
        ∑ l ∈ Finset.range (3+1), 9 * Z :=
      Finset.sum_le_sum fun l hl => k_le (by have := Finset.mem_range.mp hl; omega)
    rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul] at h₁
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h₂
    have hc := curvature_lengths T.slab e ht hd.input hx'
      ((W.annular hd hb hjb 0).2 (by norm_num)) ((W.annular hd hb hjb 1).2 le_rfl)
    have h₃ : curvatureLength T t x ≤ Z :=
      hc.1.trans (hlow hN₀ (W.positive 0).le (by norm_num) he₀ heE)
    have h₄ : curvatureGradient T t x ≤ Z :=
      hc.2.trans (hlow hN₁ (W.positive 1).le (by norm_num) he₀ heE)
    have h₅ : 18 * annulusCost B Cq * radius j ^ (-(3/2:ℝ)) * enlargedEnvelope η e j = 162 * Z := by
      change 18 * (9 * N) * R ^ (-(3/2:ℝ)) * E = _
      rw [← hrZ]
      ring
    rw [h₅]
    unfold jets
    push_cast at h₁ h₂
    linarith

end Curvature.Strategy.Selected
