import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conjugation by exponentials in a real Banach algebra

The operators `J`, `K`, `M` of `st:elliptic:gauge-notation`, the derivative of the exponential
in `st:elliptic:exponential` and the smoothness in `st:elliptic:matrix-bounds`. Integrating
`d/dt (e^{-tz} e^{tw}) = e^{-tz} (w - z) e^{tw}` gives the derivative formula
`D(e^z)[Y] = e^z M(z) Y`, and hence smoothness of `M`.
-/

open Filter MeasureTheory Set NormedSpace
open scoped ContDiff Topology Interval
noncomputable section

namespace Curvature.Elliptic.Gauge

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The conjugation `Y ↦ e^{-z} Y e^z`. -/
def C (z : A) : A →L[ℝ] A := ContinuousLinearMap.mulLeftRight ℝ A (exp (-z)) (exp z)

/-- The operator `J(z) = C(z) - Id`. -/
def J (z : A) : A →L[ℝ] A := C z - ContinuousLinearMap.id ℝ A

/-- The operator `K(z) = ∫₀¹ J(sz) ds`. -/
def K (z : A) : A →L[ℝ] A := ∫ s in (0:ℝ)..1, J (s • z)

/-- The operator `M(z) = Id + K(z)`. -/
def M (z : A) : A →L[ℝ] A := ContinuousLinearMap.id ℝ A + K z

theorem C_apply (z Y : A) : C z Y = exp (-z) * Y * exp z := rfl

theorem J_apply (z Y : A) : J z Y = exp (-z) * Y * exp z - Y := rfl

/-- Absolute convergence of the exponential series. -/
theorem exponential_summable (z : A) : Summable fun n : ℕ => ‖((n.factorial : ℝ)⁻¹) • z ^ n‖ :=
  norm_expSeries_summable' z

variable [CompleteSpace A]

theorem exp_smooth : ContDiff ℝ ∞ (exp : A → A) :=
  contDiff_iff_contDiffAt.mpr fun z => (exp_analytic (𝕂 := ℝ) z).contDiffAt

omit [CompleteSpace A] in
/-- The series bound for the exponential. The unit need not have norm one. -/
theorem norm_exp_le (z : A) : ‖exp z‖ ≤ ‖(1:A)‖ + Real.exp ‖z‖ := by
  have hs := exponential_summable z
  have hr : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) * ‖z‖ ^ n := by
    simpa [smul_eq_mul] using (norm_expSeries_summable' (𝕂 := ℝ) ‖z‖).of_norm
  have he : Real.exp ‖z‖ = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * ‖z‖ ^ n := by
    rw [Real.exp_eq_exp_ℝ,exp_eq_tsum ℝ]
    rfl
  have hb (n : ℕ) : ‖((n.factorial : ℝ)⁻¹) • z ^ n‖ ≤
      (if n = 0 then ‖(1:A)‖ else 0) + ((n.factorial : ℝ)⁻¹) * ‖z‖ ^ n := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [if_neg hn.ne',zero_add]
      gcongr
      exact norm_pow_le' z hn
  have h₁ : HasSum (fun n : ℕ => if n = 0 then ‖(1:A)‖ else 0) ‖(1:A)‖ := by
    simpa using hasSum_ite_eq (0:ℕ) ‖(1:A)‖
  rw [exp_eq_tsum ℝ,he]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb (h₁.summable.add hr)).trans_eq ?_)
  rw [h₁.summable.tsum_add hr,h₁.tsum_eq]

theorem exp_neg_mul (z : A) : exp (-z) * exp z = 1 := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [← exp_add_of_commute (Commute.refl z).neg_left,neg_add_cancel,exp_zero]

theorem exp_mul_neg (z : A) : exp z * exp (-z) = 1 := by
  simpa using exp_neg_mul (-z)

theorem C_smooth : ContDiff ℝ ∞ (C : A → A →L[ℝ] A) :=
  ((ContinuousLinearMap.mulLeftRight ℝ A).contDiff.comp (exp_smooth.comp contDiff_neg)).clm_apply
    exp_smooth

theorem J_smooth : ContDiff ℝ ∞ (J : A → A →L[ℝ] A) := C_smooth.sub contDiff_const

private theorem ray_continuous (z : A) : Continuous fun s : ℝ => J (s • z) :=
  J_smooth.continuous.comp (continuous_id.smul continuous_const)

theorem K_apply (z Y : A) : K z Y = ∫ s in (0:ℝ)..1, J (s • z) Y :=
  ContinuousLinearMap.intervalIntegral_apply ((ray_continuous z).intervalIntegrable _ _) Y

/-- The operator `M(z)` as an integral of conjugations. -/
theorem M_apply (z Y : A) : M z Y = ∫ s in (0:ℝ)..1, exp (-(s • z)) * Y * exp (s • z) := by
  have hc : Continuous fun s : ℝ => J (s • z) Y := (ray_continuous z).clm_apply continuous_const
  have he (s : ℝ) : exp (-(s • z)) * Y * exp (s • z) = Y + J (s • z) Y := by
    rw [J_apply,add_sub_cancel]
  simp only [he]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,one_smul,← K_apply]
  rfl

omit [CompleteSpace A] in
/-- The bound of the integrand on a ball, uniform in `s`. -/
theorem J_bound {z : A} {R s : ℝ} (hz : ‖z‖ ≤ R) (hs : s ∈ Icc (0:ℝ) 1) (Y : A) :
    ‖J (s • z) Y‖ ≤ ((‖(1:A)‖ + Real.exp R) ^ 2 + 1) * ‖Y‖ := by
  have hn : ‖s • z‖ ≤ R := by
    rw [norm_smul,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hz
  have h₁ : ‖exp (s • z)‖ ≤ ‖(1:A)‖ + Real.exp R :=
    (norm_exp_le _).trans (add_le_add le_rfl (Real.exp_le_exp.mpr hn))
  have h₂ : ‖exp (-(s • z))‖ ≤ ‖(1:A)‖ + Real.exp R :=
    (norm_exp_le _).trans (add_le_add le_rfl (Real.exp_le_exp.mpr ((norm_neg _).trans_le hn)))
  rw [J_apply]
  refine (norm_sub_le _ _).trans ?_
  have h₃ : ‖exp (-(s • z)) * Y * exp (s • z)‖ ≤ (‖(1:A)‖ + Real.exp R) * ‖Y‖ *
      (‖(1:A)‖ + Real.exp R) := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) h₁ (norm_nonneg _) (by positivity))
  refine (add_le_add h₃ le_rfl).trans_eq ?_
  ring

omit [CompleteSpace A] in
/-- The operator norm of `K(z)` on a ball. -/
theorem K_bound {z : A} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖K z‖ ≤ (‖(1:A)‖ + Real.exp R) ^ 2 + 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun s => J (s • z)) (C := (‖(1:A)‖ + Real.exp R) ^ 2 + 1) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (J_bound hz ⟨hs.1.le,hs.2⟩)
  simpa [K] using h

/-- The operator `K(z)` depends continuously on `z` in the operator norm. -/
theorem K_continuous : Continuous (K : A → A →L[ℝ] A) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : A) (s : ℝ) => J (s • z))
    (J_smooth.continuous.comp (continuous_snd.smul continuous_fst)) 0 1

/-- The increment of the exponential, integrated along the segment from `z` to `w`. -/
theorem duhamel (z w : A) : exp (-z) * exp w - 1 =
    ∫ t in (0:ℝ)..1, exp (-(t • z)) * (w - z) * exp (t • w) := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => exp (-(u • z)) * exp (u • w))
      (exp (-(t • z)) * (w - z) * exp (t • w)) t := by
    have h₁ := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-z) t
    have h₂ := hasDerivAt_exp_smul_const' (𝕂 := ℝ) w t
    simp only [smul_neg] at h₁
    refine (h₁.mul h₂).congr_deriv ?_
    noncomm_ring
  have hc : Continuous fun t : ℝ => exp (-(t • z)) * (w - z) * exp (t • w) :=
    ((exp_smooth.continuous.comp (continuous_id.smul continuous_const).neg).mul
      continuous_const).mul (exp_smooth.continuous.comp (continuous_id.smul continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  simp

/-- The derivative of the exponential. -/
theorem hasFDerivAt_exponential (z : A) :
    HasFDerivAt (exp : A → A) ((ContinuousLinearMap.mul ℝ A (exp z)).comp (M z)) z := by
  have hf : HasFDerivAt (exp : A → A) (fderiv ℝ exp z) z :=
    (exp_smooth.differentiable (by simp) z).hasFDerivAt
  refine hf.congr_fderiv (ContinuousLinearMap.ext fun Y => ?_)
  let Φ : ℝ → A := fun h => ∫ t in (0:ℝ)..1, exp (-(t • z)) * Y * exp (t • (z + h • Y))
  have hΦ : Continuous Φ := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (h t : ℝ) => exp (-(t • z)) * Y * exp (t • (z + h • Y))) ?_ 0 1
    exact ((exp_smooth.continuous.comp (continuous_snd.smul continuous_const).neg).mul
      continuous_const).mul (exp_smooth.continuous.comp (continuous_snd.smul
        (continuous_const.add (continuous_fst.smul continuous_const))))
  have hi (h : ℝ) : exp (-z) * exp (z + h • Y) = 1 + h • Φ h := by
    have hd := duhamel z (z + h • Y)
    rw [sub_eq_iff_eq_add'] at hd
    rw [hd,← intervalIntegral.integral_smul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [add_sub_cancel_left,mul_smul_comm,smul_mul_assoc]
  have h₁ : HasDerivAt (fun h : ℝ => exp (-z) * exp (z + h • Y))
      (exp (-z) * fderiv ℝ exp z Y) 0 := by
    have hl : HasDerivAt (fun h : ℝ => z + h • Y) Y 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const Y).const_add z
    have hf' : HasFDerivAt (exp : A → A) (fderiv ℝ exp z) (z + (0:ℝ) • Y) := by simpa using hf
    exact (hf'.comp_hasDerivAt 0 hl).const_mul _
  have h₂ : HasDerivAt (fun h : ℝ => 1 + h • Φ h) (Φ 0) 0 := by
    refine HasDerivAt.const_add _ (hasDerivAt_iff_tendsto_slope.mpr ?_)
    refine ((hΦ.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    simp [slope_def_module,smul_smul,inv_mul_cancel₀ hh']
  have he : exp (-z) * fderiv ℝ exp z Y = Φ 0 :=
    h₁.unique (h₂.congr_of_eventuallyEq (.of_forall hi))
  have hm : Φ 0 = M z Y := by
    rw [M_apply]
    simp [Φ]
  change fderiv ℝ exp z Y = exp z * M z Y
  rw [← hm,← he,← mul_assoc,exp_mul_neg,one_mul]

theorem fderiv_exponential (z Y : A) : fderiv ℝ (exp : A → A) z Y = exp z * M z Y := by
  rw [(hasFDerivAt_exponential z).fderiv]
  rfl

/-- The derivative of the inverse exponential. -/
theorem hasFDerivAt_exponential_neg (z : A) :
    HasFDerivAt (fun z : A => exp (-z))
      (-((ContinuousLinearMap.mul ℝ A).flip (exp (-z))).comp (M z)) z := by
  have hs : ContDiff ℝ ∞ fun z : A => exp (-z) := exp_smooth.comp contDiff_neg
  have hf : HasFDerivAt (fun z : A => exp (-z)) (fderiv ℝ (fun z : A => exp (-z)) z) z :=
    (hs.differentiable (by simp) z).hasFDerivAt
  refine hf.congr_fderiv (ContinuousLinearMap.ext fun Y => ?_)
  have hp := hf.mul' (hasFDerivAt_exponential z)
  have hc : HasFDerivAt (fun z : A => exp (-z) * exp z) (0 : A →L[ℝ] A) z := by
    simp only [exp_neg_mul]
    exact hasFDerivAt_const _ _
  have h := DFunLike.congr_fun (hp.unique hc) Y
  change exp (-z) * (exp z * M z Y) + fderiv ℝ (fun z : A => exp (-z)) z Y * exp z = 0 at h
  rw [← mul_assoc,exp_neg_mul,one_mul] at h
  change fderiv ℝ (fun z : A => exp (-z)) z Y = -(M z Y * exp (-z))
  have h' := congrArg (· * exp (-z)) (eq_neg_of_add_eq_zero_right h)
  simpa only [mul_assoc,exp_mul_neg,mul_one,neg_mul] using h'

/-- The operator `M` through the derivative of the exponential. -/
theorem M_eq (z : A) : M z =
    (ContinuousLinearMap.mul ℝ A (exp (-z))).comp (fderiv ℝ (exp : A → A) z) := by
  refine ContinuousLinearMap.ext fun Y => ?_
  change _ = exp (-z) * fderiv ℝ (exp : A → A) z Y
  rw [fderiv_exponential,← mul_assoc,exp_neg_mul,one_mul]

theorem M_smooth : ContDiff ℝ ∞ (M : A → A →L[ℝ] A) := by
  rw [show (M : A → A →L[ℝ] A) = _ from funext M_eq]
  exact ((ContinuousLinearMap.mul ℝ A).contDiff.comp (exp_smooth.comp contDiff_neg)).clm_comp
    (exp_smooth.fderiv_right (m := ∞) (by simp))

theorem K_smooth : ContDiff ℝ ∞ (K : A → A →L[ℝ] A) := by
  have he : (K : A → A →L[ℝ] A) = fun z => M z - ContinuousLinearMap.id ℝ A :=
    funext fun z => (add_sub_cancel_left _ _).symm
  rw [he]
  exact M_smooth.sub contDiff_const

omit [CompleteSpace A] in
theorem J_zero : J (0:A) = 0 := by
  refine ContinuousLinearMap.ext fun Y => ?_
  rw [J_apply]
  simp

omit [CompleteSpace A] in
theorem K_zero : K (0:A) = 0 := by
  simp [K,J_zero]

omit [CompleteSpace A] in
theorem M_zero : M (0:A) = ContinuousLinearMap.id ℝ A := by
  rw [M,K_zero,add_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {φ : E → A} {x : E}

/-- The product rule for the exponential of a differentiable field, in any direction. -/
theorem maurer_cartan (h : DifferentiableAt ℝ φ x) (v : E) :
    exp (-φ x) * fderiv ℝ (fun y => exp (φ y)) x v = M (φ x) (fderiv ℝ φ x v) := by
  have hd := (hasFDerivAt_exponential (φ x)).comp x h.hasFDerivAt
  rw [show (fun y => exp (φ y)) = (exp : A → A) ∘ φ from rfl,hd.fderiv]
  change exp (-φ x) * (exp (φ x) * M (φ x) (fderiv ℝ φ x v)) = _
  rw [← mul_assoc,exp_neg_mul,one_mul]

end Curvature.Elliptic.Gauge
