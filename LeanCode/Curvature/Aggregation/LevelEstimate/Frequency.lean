import Curvature.Aggregation.LevelEstimate.Averages
import Curvature.Angular.Frequency

/-!
# Two adjacent half intervals in frequency

For Lemma `opt:level`, step 1. Let `T b(λ) = ∫ e^{iλv} b(v) dv`. The difference `D b` of the
averages of `b` over `(v,v+h)` and `(v,v+2h)` has the transform `½(1-e^{-iλh}) m T b`, where `m` is
the mean of `e^{-iλr}` over `0 ≤ r ≤ h`. For `1/2 ≤ λh ≤ 1` the multiplier is at least `1/16`.
Fubini, the one-dimensional Plancherel identity and the Cauchy--Schwarz inequality give the bound
`|∫ (∫ e^{iλv} q(λ) dλ) b(v) dv| ≤ 16 √(2π) ‖q‖₂ ‖D b‖₂` for `q` on the band `[2^j,2^{j+1}]`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Aggregation.LevelEstimate

open ScalarSmoothing (len len_pos len_succ)

/-- The transform with the phase `e^{iλv}`. -/
def trans (f : ℝ → ℂ) (l : ℝ) : ℂ := ∫ v : ℝ, Complex.exp (Complex.I * l * v) * f v

theorem norm_phase (l v : ℝ) : ‖Complex.exp (Complex.I * l * v)‖ = 1 := by
  have h₁ : Complex.I * l * v = ((l * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h₁,Complex.norm_exp_ofReal_mul_I]

theorem phase_continuous (l : ℝ) : Continuous fun v : ℝ => Complex.exp (Complex.I * l * v) := by
  fun_prop

theorem trans_eq (f : ℝ → ℂ) :
    trans f = Angular.Frequency.representative (V := ℝ) ⟨1,.inr rfl⟩ f := by
  funext l
  rw [Angular.Frequency.representative_apply,trans]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have h₁ : ((1 * ⟪v,l⟫_ℝ : ℝ) : ℂ) * Complex.I = Complex.I * l * v := by
    rw [one_mul,RCLike.inner_apply,conj_trivial]
    push_cast
    ring
  exact congrArg (fun z => Complex.exp z * f v) h₁.symm

theorem trans_continuous {f : ℝ → ℂ} (hf : Integrable f) : Continuous (trans f) := by
  rw [trans_eq]
  exact (Angular.Frequency.representative_bound _ hf).2.1

/-- The Plancherel identity. -/
theorem trans_plancherel {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    eLpNorm (trans f) 2 volume = ENNReal.ofReal √(2 * π) * eLpNorm f 2 volume := by
  have h₃ := Angular.Frequency.integral_plancherel (V := ℝ) ⟨1,.inr rfl⟩ h₁ h₂
  have h₄ := Angular.Frequency.transform_norm (V := ℝ) ⟨1,.inr rfl⟩ (h₂.toLp f)
  rw [Module.finrank_self,Nat.cast_one,← Real.sqrt_eq_rpow] at h₄
  rw [trans_eq,← eLpNorm_congr_ae h₃,← Lp.enorm_def,← ofReal_norm,h₄,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),ofReal_norm,Lp.enorm_toLp]

theorem trans_shift (f : ℝ → ℂ) (r l : ℝ) :
    trans (fun v => f (v + r)) l = Complex.exp (-(Complex.I * l * r)) * trans f l := by
  rw [trans,trans,← integral_const_mul,← integral_add_right_eq_self
    (fun v : ℝ => Complex.exp (-(Complex.I * l * r)) * (Complex.exp (Complex.I * l * v) * f v)) r]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

section Average

variable {f : ℝ → ℂ} (hf : Integrable f) (hm : StronglyMeasurable f) {h : ℝ}
include hf hm

theorem shift_product (h l : ℝ) :
    Integrable (fun z : ℝ × ℝ => Complex.exp (Complex.I * l * z.1) * f (z.1 + z.2))
      ((volume : Measure ℝ).prod (volume.restrict (Ioc 0 h))) := by
  have h₁ (r : ℝ) : ∫ v : ℝ, ‖Complex.exp (Complex.I * l * v) * f (v + r)‖ = ∫ v, ‖f v‖ := by
    simp only [norm_mul,norm_phase,one_mul]
    exact integral_add_right_eq_self (fun v => ‖f v‖) r
  refine (integrable_prod_iff' ?_).mpr ⟨.of_forall fun r => ?_,?_⟩
  · exact (((phase_continuous l).comp continuous_fst).stronglyMeasurable.mul
      (hm.comp_measurable (measurable_fst.add measurable_snd))).aestronglyMeasurable
  · exact (hf.comp_add_right r).bdd_mul (phase_continuous l).aestronglyMeasurable
      (.of_forall fun v => (norm_phase l v).le)
  · simp only [h₁]
    exact integrable_const _

theorem avg_integrable (hh : 0 < h) : Integrable (avg h f) := by
  have h₁ := (shift_product hf hm h 0).integral_prod_left
  have h₂ : avg h f = fun v : ℝ => h⁻¹ • ∫ r in Ioc 0 h,
      Complex.exp (Complex.I * (0:ℝ) * v) * f (v + r) := funext fun v => by
    rw [avg,intervalIntegral.integral_of_le hh.le]
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]
  rw [h₂]
  exact h₁.smul h⁻¹

theorem trans_avg (hh : 0 < h) (l : ℝ) : trans (avg h f) l =
    (h⁻¹ • ∫ r in (0:ℝ)..h, Complex.exp (-(Complex.I * l * r))) * trans f l := by
  have h₁ (v : ℝ) : Complex.exp (Complex.I * l * v) * avg h f v =
      h⁻¹ • ∫ r in Ioc 0 h, Complex.exp (Complex.I * l * v) * f (v + r) := by
    rw [avg,intervalIntegral.integral_of_le hh.le,mul_smul_comm,integral_const_mul]
  have h₂ : ∫ v : ℝ, ∫ r in Ioc 0 h, Complex.exp (Complex.I * l * v) * f (v + r) =
      ∫ r in Ioc 0 h, ∫ v : ℝ, Complex.exp (Complex.I * l * v) * f (v + r) :=
    integral_integral_swap (shift_product hf hm h l)
  have h₃ (r : ℝ) : ∫ v : ℝ, Complex.exp (Complex.I * l * v) * f (v + r) =
      Complex.exp (-(Complex.I * l * r)) * trans f l := trans_shift f r l
  rw [trans]
  simp only [h₁]
  rw [integral_smul,h₂]
  simp only [h₃]
  rw [integral_mul_const,smul_mul_assoc,intervalIntegral.integral_of_le hh.le]

theorem trans_jump (hh : 0 < h) (l : ℝ) : trans (jump h f) l =
    (2:ℝ)⁻¹ • ((1 - Complex.exp (-(Complex.I * l * h))) *
      (h⁻¹ • ∫ r in (0:ℝ)..h, Complex.exp (-(Complex.I * l * r)))) * trans f l := by
  have hi := avg_integrable hf hm hh
  have hj (g : ℝ → ℂ) (hg : Integrable g) :
      Integrable fun v : ℝ => Complex.exp (Complex.I * l * v) * g v :=
    hg.bdd_mul (phase_continuous l).aestronglyMeasurable (.of_forall fun v => (norm_phase l v).le)
  have h₁ : trans (jump h f) l = (2:ℝ)⁻¹ •
      (trans (avg h f) l - trans (fun v => avg h f (v + h)) l) := by
    rw [trans,trans,trans,← integral_sub (hj _ hi) (hj _ (hi.comp_add_right h)),← integral_smul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [jump,mul_smul_comm,mul_sub]
  rw [h₁,trans_shift,trans_avg hf hm hh]
  simp only [Complex.real_smul]
  ring

/-- The multiplier of the difference is bounded below on `1/2 ≤ λh ≤ 1`. -/
theorem trans_le_jump (hh : 0 < h) {l : ℝ} (hl : 1 / 2 ≤ l * h) (hl' : l * h ≤ 1) :
    ‖trans f l‖ ≤ 16 * ‖trans (jump h f) l‖ := by
  have hx : 0 < l * h := by linarith
  have hl₀ : 0 < l := pos_of_mul_pos_left hx hh.le
  set e : ℂ := Complex.exp (-(Complex.I * l * h))
  have h₁ : ∫ r in (0:ℝ)..h, Complex.exp (-(Complex.I * l * r)) = (1 - e) / (Complex.I * l) := by
    have hc : -(Complex.I * l) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hl₀.ne'))
    have h₂ := integral_exp_mul_complex (a := 0) (b := h) hc
    simp only [neg_mul] at h₂
    rw [h₂,Complex.ofReal_zero,mul_zero,neg_zero,Complex.exp_zero,div_neg,← neg_div,neg_sub]
  have h₂ : l * h / 2 ≤ ‖1 - e‖ := by
    have h₃ : e = Complex.exp (Complex.I * ((-(l * h) : ℝ) : ℂ)) := by
      refine congrArg Complex.exp ?_
      push_cast
      ring
    have h₄ := Real.mul_le_sin (x := l * h / 2) (by linarith)
      (by linarith [Real.pi_gt_three])
    have h₅ : (1:ℝ) / 2 ≤ 2 / π := by
      rw [div_le_div_iff₀ two_pos Real.pi_pos]
      linarith [Real.pi_le_four]
    rw [norm_sub_rev,h₃,Complex.norm_exp_I_mul_ofReal_sub_one,neg_div,Real.sin_neg,mul_neg,
      norm_neg,Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_right h₅ (by linarith : 0 ≤ l * h / 2)]
  have h₃ : ‖(2:ℝ)⁻¹ • ((1 - e) * (h⁻¹ • ∫ r in (0:ℝ)..h, Complex.exp (-(Complex.I * l * r))))‖ =
      ‖1 - e‖ ^ 2 / (2 * (l * h)) := by
    rw [h₁,norm_smul,norm_mul,norm_smul,norm_div,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹),
      Real.norm_of_nonneg (inv_nonneg.mpr hh.le),Real.norm_of_nonneg hl₀.le]
    field_simp
  have h₄ : 1 / 16 ≤ ‖1 - e‖ ^ 2 / (2 * (l * h)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ l * h / 2) h₂]
  rw [trans_jump hf hm hh,norm_mul,h₃]
  nlinarith [norm_nonneg (trans f l)]

end Average

end Curvature.Aggregation.LevelEstimate
