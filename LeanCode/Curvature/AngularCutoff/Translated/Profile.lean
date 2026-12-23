import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profile of the translated cutoffs

For Theorem `st:angular:fixed-cutoffs:construction`. The profile `β` is one for `s ≤ 1` and zero for
`s ≥ 4`. In an inner product space the cutoff `β((|z-c|²+h²)/R²)` has first and second derivatives
at most `4M₁/R` and `(16M₂+2M₁)/R²`, because the derivatives of `β` vanish for `|z-c| > 2R`.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.AngularCutoff.Translated

/-- The profile `β(s) = H(4-s)/(H(4-s)+H(s-1))` for the exponential glue function `H`. -/
def beta (s : ℝ) : ℝ := expNegInvGlue (4 - s) / (expNegInvGlue (4 - s) + expNegInvGlue (s - 1))

theorem denominator_pos (s : ℝ) : 0 < expNegInvGlue (4 - s) + expNegInvGlue (s - 1) := by
  rcases le_or_gt s 1 with h | h
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by linarith))
      (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (by linarith))

theorem beta_smooth : ContDiff ℝ ∞ beta := by
  have h₁ : ContDiff ℝ ∞ fun s : ℝ => expNegInvGlue (4 - s) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have h₂ : ContDiff ℝ ∞ fun s : ℝ => expNegInvGlue (s - 1) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  exact h₁.div (h₁.add h₂) fun s => (denominator_pos s).ne'

theorem beta_mem (s : ℝ) : beta s ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (expNegInvGlue.nonneg _) (denominator_pos s).le,
    (div_le_one (denominator_pos s)).mpr (le_add_of_nonneg_right (expNegInvGlue.nonneg _))⟩

theorem beta_one {s : ℝ} (hs : s ≤ 1) : beta s = 1 := by
  rw [beta,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs),add_zero]
  exact div_self (expNegInvGlue.pos_of_pos (by linarith)).ne'

theorem beta_zero {s : ℝ} (hs : 4 ≤ s) : beta s = 0 := by
  rw [beta,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs),zero_div]

theorem deriv_locally {s k : ℝ} (h : beta =ᶠ[𝓝 s] fun _ => k) :
    deriv beta s = 0 ∧ deriv (deriv beta) s = 0 := by
  have h' : deriv beta =ᶠ[𝓝 s] fun _ => 0 := h.deriv.trans (.of_forall fun x => deriv_const x k)
  exact ⟨h'.eq_of_nhds,h'.deriv_eq.trans (deriv_const s (0:ℝ))⟩

/-- The first two derivatives of the profile vanish off `[1,4]`. -/
theorem deriv_zero {s : ℝ} (hs : s ∉ Icc (1:ℝ) 4) :
    deriv beta s = 0 ∧ deriv (deriv beta) s = 0 := by
  rcases not_and_or.mp hs with h | h
  · exact deriv_locally ((gt_mem_nhds (not_le.mp h)).mono fun _ h => beta_one (le_of_lt h))
  · exact deriv_locally ((lt_mem_nhds (not_le.mp h)).mono fun _ h => beta_zero (le_of_lt h))

/-- The supremum `M₁` of the absolute first derivative of the profile. -/
def firstSup : ℝ := ⨆ s, |deriv beta s|

/-- The supremum `M₂` of the absolute second derivative of the profile. -/
def secondSup : ℝ := ⨆ s, |deriv (deriv beta) s|

theorem deriv_smooth : ContDiff ℝ ∞ (deriv beta) :=
  (beta_smooth.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'

theorem deriv2_smooth : ContDiff ℝ ∞ (deriv (deriv beta)) :=
  (deriv_smooth.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'

private theorem compact_sup {k : ℝ → ℝ} (hk : Continuous k) (h : ∀ s ∉ Icc (1:ℝ) 4, k s = 0)
    (s : ℝ) : |k s| ≤ ⨆ s, |k s| := by
  obtain ⟨C,hC⟩ := (HasCompactSupport.intro isCompact_Icc h).exists_bound_of_continuous hk
  exact le_ciSup (f := fun s => |k s|) ⟨C,forall_mem_range.mpr hC⟩ s

theorem first_le (s : ℝ) : |deriv beta s| ≤ firstSup :=
  compact_sup deriv_smooth.continuous (fun _ h => (deriv_zero h).1) s

theorem second_le (s : ℝ) : |deriv (deriv beta) s| ≤ secondSup :=
  compact_sup deriv2_smooth.continuous (fun _ h => (deriv_zero h).2) s

theorem first_nonneg : 0 ≤ firstSup := (abs_nonneg _).trans (first_le 0)

theorem second_nonneg : 0 ≤ secondSup := (abs_nonneg _).trans (second_le 0)

/-! ### Cutoffs in an inner product space -/

variable {E : Type*} [NormedAddCommGroup E] {c z : E} {h R : ℝ}

/-- The argument `(|z-c|²+h²)/R²` of the profile. -/
def argument (c : E) (h R : ℝ) (z : E) : ℝ := (‖z - c‖ ^ 2 + h ^ 2) / R ^ 2

/-- The cutoff `β((|z-c|²+h²)/R²)`. -/
def cutoff (c : E) (h R : ℝ) (z : E) : ℝ := beta (argument c h R z)

theorem cutoff_mem (c : E) (h R : ℝ) (z : E) : cutoff c h R z ∈ Icc (0:ℝ) 1 := beta_mem _

theorem cutoff_one (hR : 0 < R) (hz : ‖z - c‖ ^ 2 + h ^ 2 ≤ R ^ 2) : cutoff c h R z = 1 :=
  beta_one ((div_le_one (by positivity)).mpr hz)

theorem cutoff_support (hR : 0 < R) :
    tsupport (cutoff c h R) ⊆ {z | ‖z - c‖ ^ 2 + h ^ 2 ≤ (2 * R) ^ 2} := by
  refine closure_minimal (fun z hz => ?_) (isClosed_le (by fun_prop) continuous_const)
  by_contra hc
  refine hz (beta_zero ((le_div_iff₀ (by positivity)).mpr ?_))
  have : (2 * R) ^ 2 < ‖z - c‖ ^ 2 + h ^ 2 := not_le.mp hc
  linarith

theorem cutoff_ball (hR : 0 < R) : tsupport (cutoff c h R) ⊆ closedBall c (2 * R) :=
  fun z hz => mem_closedBall_iff_norm.mpr
    ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      ((le_add_of_nonneg_right (sq_nonneg h)).trans (cutoff_support hR hz)))

theorem far (hR : 0 < R) (hz : 2 * R < ‖z - c‖) : argument c h R z ∉ Icc (1:ℝ) 4 := by
  refine fun hm => (not_le.mpr ?_) hm.2
  rw [argument,lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg h,mul_pos hR hR]

variable [InnerProductSpace ℝ E]

theorem argument_deriv (c : E) (h R : ℝ) (z : E) :
    HasFDerivAt (argument c h R) ((2 / R ^ 2) • innerSL ℝ (z - c)) z := by
  have h₁ := ((((hasFDerivAt_id z).sub_const c).norm_sq).add_const (h ^ 2)).mul_const
    ((R ^ 2)⁻¹)
  refine (h₁.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq
    (.of_forall fun z => ?_)
  · change (R ^ 2)⁻¹ * (2 • ⟪z - c,v⟫) = 2 / R ^ 2 * ⟪z - c,v⟫
    rw [two_nsmul]
    ring
  · exact div_eq_mul_inv _ _

theorem cutoff_smooth (c : E) (h R : ℝ) : ContDiff ℝ ∞ (cutoff c h R) :=
  beta_smooth.comp ((((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).div_const _)

theorem cutoff_compact [FiniteDimensional ℝ E] (hR : 0 < R) :
    HasCompactSupport (cutoff c h R) :=
  (isCompact_closedBall c (2 * R)).of_isClosed_subset (isClosed_tsupport _) (cutoff_ball hR)

theorem cutoff_first (c : E) (h R : ℝ) (z v : E) : fderiv ℝ (cutoff c h R) z v =
    deriv beta (argument c h R z) * (2 / R ^ 2 * ⟪z - c,v⟫) :=
  DFunLike.congr_fun (((beta_smooth.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
    (argument_deriv c h R z)).fderiv) v

theorem cutoff_second (c : E) (h R : ℝ) (z v w : E) :
    fderiv ℝ (fderiv ℝ (cutoff c h R)) z v w =
      deriv (deriv beta) (argument c h R z) * (2 / R ^ 2 * ⟪z - c,v⟫) * (2 / R ^ 2 * ⟪z - c,w⟫) +
        deriv beta (argument c h R z) * (2 / R ^ 2 * ⟪v,w⟫) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ (cutoff c h R)) :=
    (cutoff_smooth c h R).fderiv_right (by simp)
  have h₁ : HasFDerivAt (fun z => fderiv ℝ (cutoff c h R) z w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (cutoff c h R)) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z
      (hD.differentiable (by simp) z).hasFDerivAt
  have h₂ : HasFDerivAt (fun z => deriv beta (argument c h R z))
      (deriv (deriv beta) (argument c h R z) • ((2 / R ^ 2) • innerSL ℝ (z - c))) z :=
    (deriv_smooth.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
      (argument_deriv c h R z)
  have h₃ : HasFDerivAt (fun z => 2 / R ^ 2 * ⟪z - c,w⟫) ((2 / R ^ 2) • innerSL ℝ w) z := by
    refine (((innerSL ℝ w).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)).const_mul
      (2 / R ^ 2)).congr_of_eventuallyEq (.of_forall fun z => ?_)
    exact congrArg (2 / R ^ 2 * ·) (real_inner_comm _ _)
  have h₄ := DFunLike.congr_fun ((h₁.congr_of_eventuallyEq
    (.of_forall fun z => (cutoff_first c h R z w).symm)).unique (h₂.mul h₃)) v
  change fderiv ℝ (fderiv ℝ (cutoff c h R)) z v w =
    deriv beta (argument c h R z) * (2 / R ^ 2 * ⟪w,v⟫) + 2 / R ^ 2 * ⟪z - c,w⟫ *
      (deriv (deriv beta) (argument c h R z) * (2 / R ^ 2 * ⟪z - c,v⟫)) at h₄
  rw [h₄,real_inner_comm v w]
  ring

theorem slope (hR : 0 < R) (hz : ‖z - c‖ ≤ 2 * R) (v : E) :
    |2 / R ^ 2 * ⟪z - c,v⟫| ≤ 4 / R * ‖v‖ := by
  rw [abs_mul,abs_of_pos (by positivity)]
  calc
    _ ≤ 2 / R ^ 2 * (2 * R * ‖v‖) := by
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = _ := by field_simp; ring

/-- The first derivative is at most `4M₁/R`. -/
theorem first_bound (hR : 0 < R) (z : E) : ‖fderiv ℝ (cutoff c h R) z‖ ≤ 4 * firstSup / R := by
  have h₀ : 0 ≤ 4 * firstSup / R := div_nonneg (mul_nonneg (by norm_num) first_nonneg) hR.le
  refine ContinuousLinearMap.opNorm_le_bound _ h₀ fun v => ?_
  rw [cutoff_first,Real.norm_eq_abs,abs_mul]
  rcases le_or_gt ‖z - c‖ (2 * R) with hz | hz
  · refine (mul_le_mul (first_le _) (slope hR hz v) (abs_nonneg _) first_nonneg).trans_eq ?_
    ring
  · rw [(deriv_zero (far hR hz)).1,abs_zero,zero_mul]
    exact mul_nonneg h₀ (norm_nonneg _)

/-- The second derivative is at most `(16M₂+2M₁)/R²`. -/
theorem second_bound (hR : 0 < R) (z : E) :
    ‖fderiv ℝ (fderiv ℝ (cutoff c h R)) z‖ ≤ (16 * secondSup + 2 * firstSup) / R ^ 2 := by
  have h₀ : 0 ≤ (16 * secondSup + 2 * firstSup) / R ^ 2 :=
    div_nonneg (add_nonneg (mul_nonneg (by norm_num) second_nonneg)
      (mul_nonneg (by norm_num) first_nonneg)) (sq_nonneg R)
  refine ContinuousLinearMap.opNorm_le_bound₂ _ h₀ fun v w => ?_
  rw [cutoff_second,Real.norm_eq_abs]
  rcases le_or_gt ‖z - c‖ (2 * R) with hz | hz
  · have h₁ : |deriv (deriv beta) (argument c h R z) * (2 / R ^ 2 * ⟪z - c,v⟫) *
        (2 / R ^ 2 * ⟪z - c,w⟫)| ≤ secondSup * (4 / R * ‖v‖) * (4 / R * ‖w‖) := by
      rw [abs_mul,abs_mul]
      have hv : 0 ≤ 4 / R * ‖v‖ := by positivity
      exact mul_le_mul (mul_le_mul (second_le _) (slope hR hz v) (abs_nonneg _) second_nonneg)
        (slope hR hz w) (abs_nonneg _) (mul_nonneg second_nonneg hv)
    have h₂ : |deriv beta (argument c h R z) * (2 / R ^ 2 * ⟪v,w⟫)| ≤
        firstSup * (2 / R ^ 2 * (‖v‖ * ‖w‖)) := by
      rw [abs_mul,abs_mul,abs_of_pos (show 0 < 2 / R ^ 2 by positivity)]
      exact mul_le_mul (first_le _) (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
        (by positivity)) (by positivity) first_nonneg
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    field_simp
    ring
  · obtain ⟨h₁,h₂⟩ := deriv_zero (far (h := h) hR hz)
    rw [h₁,h₂,zero_mul,zero_mul,zero_mul,add_zero,abs_zero]
    exact mul_nonneg (mul_nonneg h₀ (norm_nonneg _)) (norm_nonneg _)

end Curvature.AngularCutoff.Translated
