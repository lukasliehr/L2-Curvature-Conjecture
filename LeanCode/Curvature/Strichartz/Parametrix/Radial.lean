import Curvature.Strichartz.Parametrix.Hypotheses

/-!
# The radial integral of the composition kernel

For a smooth cutoff `κ` with compact support in `(0,∞)` let `ρ(r) = r²|κ(r)|²`. The integral
`∫₀^∞ e^{iλG}|κ(λ/Λ)|²λ² dλ` is bounded by `2cΛ³/(1+Λ²G²)`, where `c` is the larger one of the `L¹`
norms of `ρ` and `ρ''`. This is Step 3 of `st:strichartz-energy-bridge:kernel`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Strichartz

/-- Smooth complex cutoffs with compact support in `(0,∞)`. -/
structure RadialCutoff (κ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ κ
  compact : HasCompactSupport κ
  positive : tsupport κ ⊆ Ioi 0

/-- The density `ρ(r) = r²|κ(r)|²`. -/
def radialDensity (κ : ℝ → ℂ) (r : ℝ) : ℝ := r ^ 2 * ‖κ r‖ ^ 2

/-- The larger one of the norms of `ρ` and `ρ''` in `L¹(0,∞)`. -/
def radialSize (κ : ℝ → ℂ) : ℝ := max (∫ r in Ioi (0:ℝ), |radialDensity κ r|)
  (∫ r in Ioi (0:ℝ), |deriv (deriv (radialDensity κ)) r|)

/-- The integral `∫₀^∞ e^{iλG}|κ(cλ)|²λ² dλ`. -/
def radialIntegral (κ : ℝ → ℂ) (c G : ℝ) : ℂ := ∫ r in Ioi (0:ℝ),
  Complex.exp (Complex.I * (r * G : ℝ)) * ((r ^ 2 * ‖κ (c * r)‖ ^ 2 : ℝ) : ℂ)

namespace RadialCutoff

variable {κ : ℝ → ℂ} (K : RadialCutoff κ)
include K

theorem bounded : ∃ C : ℝ, ∀ r, ‖κ r‖ ≤ C :=
  K.smooth.continuous.bounded_above_of_compact_support K.compact

theorem zero {r : ℝ} (hr : r ≤ 0) : κ r = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hr.not_gt (K.positive h)

theorem density_smooth : ContDiff ℝ ∞ (radialDensity κ) :=
  (contDiff_id.pow 2).mul (K.smooth.norm_sq ℝ)

theorem density_compact : HasCompactSupport (radialDensity κ) :=
  K.compact.mono fun r hr h => hr (by simp [radialDensity,h])

theorem density_support : tsupport (radialDensity κ) ⊆ Ioi 0 :=
  (closure_mono (show Function.support (radialDensity κ) ⊆ Function.support κ from
    fun r hr h => hr (by simp [radialDensity,h]))).trans K.positive

theorem derivatives : Continuous (deriv (radialDensity κ)) ∧
    Continuous (deriv (deriv (radialDensity κ))) ∧
    (∀ r, HasDerivAt (radialDensity κ) (deriv (radialDensity κ) r) r) ∧
    ∀ r, HasDerivAt (deriv (radialDensity κ)) (deriv (deriv (radialDensity κ)) r) r := by
  have h₁ : ContDiff ℝ ∞ (deriv (radialDensity κ)) :=
    (contDiff_infty_iff_deriv.mp K.density_smooth).2
  have h₂ : ContDiff ℝ ∞ (deriv (deriv (radialDensity κ))) := (contDiff_infty_iff_deriv.mp h₁).2
  exact ⟨h₁.continuous,h₂.continuous,
    fun r => (K.density_smooth.differentiable (by simp) r).hasDerivAt,
    fun r => (h₁.differentiable (by simp) r).hasDerivAt⟩

/-- Integration over the half line of a function supported in it. -/
theorem half_line {f : ℝ → ℂ} (hf : tsupport f ⊆ tsupport (radialDensity κ)) :
    ∫ r in Ioi (0:ℝ), f r = ∫ r, f r :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hr =>
    image_eq_zero_of_notMem_tsupport fun h => hr (K.density_support (hf h))

omit K in
theorem exp_deriv (w r : ℝ) (hw : w ≠ 0) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s * w : ℝ)) / (Complex.I * w))
      (Complex.exp (Complex.I * (r * w : ℝ))) r := by
  have hz : Complex.I * (w:ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hw)
  have h := (((((hasDerivAt_id r).mul_const w).ofReal_comp).const_mul
    Complex.I).cexp).div_const (Complex.I * w)
  refine h.congr_deriv ?_
  rw [one_mul,mul_div_assoc,div_self hz,mul_one]
  rfl

omit K in
/-- One integration by parts. -/
theorem parts {f f' : ℝ → ℝ} (hc : Continuous f) (hc' : Continuous f') (hs : HasCompactSupport f)
    (hs' : HasCompactSupport f') (hd : ∀ r, HasDerivAt f (f' r) r) {w : ℝ} (hw : w ≠ 0) :
    ‖∫ r, (f r : ℂ) * Complex.exp (Complex.I * (r * w : ℝ))‖ =
      |w|⁻¹ * ‖∫ r, (f' r : ℂ) * Complex.exp (Complex.I * (r * w : ℝ))‖ := by
  have he : Continuous fun r : ℝ => Complex.exp (Complex.I * (r * w : ℝ)) := by fun_prop
  have hp (φ : ℝ → ℝ) (hφ : Continuous φ) (h : HasCompactSupport φ) (ψ : ℝ → ℂ)
      (hψ : Continuous ψ) : Integrable ((fun r => (φ r : ℂ)) * ψ) :=
    ((Complex.continuous_ofReal.comp hφ).mul hψ).integrable_of_hasCompactSupport
      ((h.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun r => (f r : ℂ))
    (u' := fun r => (f' r : ℂ)) (fun r _ => (hd r).ofReal_comp) (fun r _ => exp_deriv w r hw)
    (hp f hc hs _ he) (hp f' hc' hs' _ (he.div_const _)) (hp f hc hs _ (he.div_const _))
  rw [h,norm_neg]
  have hr : (fun r => (f' r : ℂ) * (Complex.exp (Complex.I * (r * w : ℝ)) / (Complex.I * w))) =
      fun r => (Complex.I * w)⁻¹ * ((f' r : ℂ) * Complex.exp (Complex.I * (r * w : ℝ))) := by
    funext r
    rw [div_eq_mul_inv]
    ring
  rw [hr,integral_const_mul,norm_mul,norm_inv,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs]

theorem norm_integral_exp_le {f : ℝ → ℝ} (hf : tsupport f ⊆ tsupport (radialDensity κ)) (w : ℝ) :
    ‖∫ r, (f r : ℂ) * Complex.exp (Complex.I * (r * w : ℝ))‖ ≤ ∫ r in Ioi (0:ℝ), |f r| := by
  have he : tsupport (fun r => (f r : ℂ) * Complex.exp (Complex.I * (r * w : ℝ))) ⊆
      tsupport (radialDensity κ) :=
    (closure_mono (show Function.support (fun r => (f r : ℂ) *
      Complex.exp (Complex.I * (r * w : ℝ))) ⊆ Function.support f from
        fun r hr h => hr (by simp [h]))).trans hf
  rw [← K.half_line he]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun r => ?_))
  change ‖(f r : ℂ) * Complex.exp (Complex.I * (r * w : ℝ))‖ = |f r|
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp_I_mul_ofReal,mul_one]

omit K in
theorem size_nonneg : 0 ≤ radialSize κ :=
  le_max_of_le_left (integral_nonneg fun _ => abs_nonneg _)

/-- The bounds of the oscillating integral of `ρ` for all frequencies. -/
theorem oscillation_le (w : ℝ) :
    ‖∫ r, (radialDensity κ r : ℂ) * Complex.exp (Complex.I * (r * w : ℝ))‖ ≤
      2 * radialSize κ / (1 + w ^ 2) := by
  obtain ⟨c₁,c₂,d₁,d₂⟩ := K.derivatives
  have hz : HasCompactSupport (radialDensity κ) := K.density_compact
  have h₁ : ‖∫ r, (radialDensity κ r : ℂ) * Complex.exp (Complex.I * (r * w : ℝ))‖ ≤
      radialSize κ := (K.norm_integral_exp_le subset_rfl w).trans (le_max_left _ _)
  rw [le_div_iff₀ (by positivity)]
  have hs := size_nonneg (κ := κ)
  by_cases hw : |w| ≤ 1
  · have : w ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one w).mpr hw
    nlinarith
  · have hw₁ : 1 < |w| := not_le.mp hw
    have hw₀ : w ≠ 0 := abs_pos.mp (one_pos.trans hw₁)
    have h₂ : ‖∫ r, ((deriv (deriv (radialDensity κ)) r : ℝ) : ℂ) *
        Complex.exp (Complex.I * (r * w : ℝ))‖ ≤ radialSize κ :=
      (K.norm_integral_exp_le (tsupport_deriv_subset.trans tsupport_deriv_subset) w).trans
        (le_max_right _ _)
    rw [parts K.density_smooth.continuous c₁ hz hz.deriv d₁ hw₀,
      parts c₁ c₂ hz.deriv hz.deriv.deriv d₂ hw₀]
    set n := ‖∫ r, ((deriv (deriv (radialDensity κ)) r : ℝ) : ℂ) *
      Complex.exp (Complex.I * (r * w : ℝ))‖
    have hn : 0 ≤ n := norm_nonneg _
    have hq : 1 < w ^ 2 := by rw [← sq_abs]; nlinarith
    have he : |w|⁻¹ * (|w|⁻¹ * n) * (1 + w ^ 2) = n * ((w ^ 2)⁻¹ + 1) := by
      rw [← sq_abs w]
      field_simp
    rw [he]
    have := inv_le_one_of_one_le₀ hq.le
    nlinarith

/-- Step 3 of `st:strichartz-energy-bridge:kernel`. -/
theorem radialIntegral_le {Λ : ℝ} (hΛ : 0 < Λ) (G : ℝ) : ‖radialIntegral κ Λ⁻¹ G‖ ≤
    2 * radialSize κ * Λ ^ 3 / (1 + Λ ^ 2 * G ^ 2) := by
  have h := integral_comp_mul_left_Ioi (fun r : ℝ => Complex.exp (Complex.I * (r * G : ℝ)) *
    ((r ^ 2 * ‖κ (Λ⁻¹ * r)‖ ^ 2 : ℝ) : ℂ)) 0 hΛ
  rw [mul_zero] at h
  have h₁ : radialIntegral κ Λ⁻¹ G = (Λ:ℂ) ^ 3 *
      ∫ r, (radialDensity κ r : ℂ) * Complex.exp (Complex.I * (r * (Λ * G) : ℝ)) := by
    have he : tsupport (fun r => (radialDensity κ r : ℂ) *
        Complex.exp (Complex.I * (r * (Λ * G) : ℝ))) ⊆ tsupport (radialDensity κ) :=
      closure_mono (show Function.support (fun r => (radialDensity κ r : ℂ) *
        Complex.exp (Complex.I * (r * (Λ * G) : ℝ))) ⊆ Function.support (radialDensity κ) from
          fun r hr h => hr (by simp [h]))
    rw [← K.half_line he,radialIntegral,← integral_const_mul]
    have hr := congrArg (fun z : ℂ => (Λ:ℂ) * z) h
    simp only [Complex.real_smul,Complex.ofReal_inv] at hr
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hΛ.ne'),← integral_const_mul] at hr
    refine hr.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_)
    simp only [inv_mul_cancel_left₀ hΛ.ne',radialDensity,mul_assoc,mul_left_comm Λ r G]
    push_cast
    ring
  rw [h₁,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hΛ.le,← mul_pow]
  refine (mul_le_mul_of_nonneg_left (K.oscillation_le (Λ * G)) (by positivity)).trans_eq ?_
  ring

end RadialCutoff
end Curvature.Strichartz
