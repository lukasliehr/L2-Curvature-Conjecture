import Curvature.Sobolev.ThreeSmooth
import Curvature.Sobolev.Cutoff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The annulus contribution to the homogeneous Sobolev inequality

Part (b) of `sc:fourier:sobolev-three`. The two sides of the annulus are
included, and its volume is evaluated by subtraction of the inner open
ball. A second bound applies to square integrability with a radial weight.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal Real Topology ContDiff

namespace Curvature.Sobolev

variable {R : ℝ}

def annulus (R : ℝ) : Set (Domain 3) := closedBall 0 (2 * R) \ ball 0 R

theorem mem_annulus {x : Domain 3} : x ∈ annulus R ↔ R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R := by
  simp [annulus, mem_closedBall, mem_ball, and_comm]

theorem annulus_measurable (R : ℝ) : MeasurableSet (annulus R) :=
  measurableSet_closedBall.diff measurableSet_ball

theorem annulus_volume (hR : 0 < R) :
    volume (annulus R) = ENNReal.ofReal R ^ 3 * ENNReal.ofReal (28 * π / 3) := by
  have hs : ball (0 : Domain 3) R ⊆ closedBall 0 (2 * R) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  rw [annulus, measure_sdiff hs measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hR.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def cutoffR (R : ℝ) (x : Domain 3) := cutoff (R⁻¹ • x)

theorem cutoffR_smooth (R : ℝ) : ContDiff ℝ ∞ (cutoffR R) :=
  cutoff_smooth.comp (f := fun x ↦ R⁻¹ • x) (by fun_prop)

theorem cutoffR_zero (hR : 0 < R) {x : Domain 3} (hx : 2 * R ≤ ‖x‖) : cutoffR R x = 0 := by
  apply cutoff_zero
  rw [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hR, mul_comm]
  exact hx

theorem cutoffR_compact (hR : 0 < R) : HasCompactSupport (cutoffR R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
  exact Function.support_subset_iff'.mpr fun x hx ↦
    cutoffR_zero hR (le_of_not_ge (by simpa [mem_closedBall] using hx))

theorem cutoffR_gradient (R : ℝ) (x : Domain 3) :
    classicalGradient (cutoffR R) x = R⁻¹ • classicalGradient cutoff (R⁻¹ • x) := by
  have hh := (cutoff_smooth.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹)
  have he : fderiv ℝ (cutoffR R) x = (fderiv ℝ cutoff (R⁻¹ • x)).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ (Domain 3)) := hh.fderiv
  ext j
  simp [classicalGradient, he]

theorem cutoffR_gradient_off (hR : 0 < R) {x : Domain 3} (hx : x ∉ annulus R) :
    classicalGradient (cutoffR R) x = 0 := by
  have h : ∃ c : ℝ, cutoffR R =ᶠ[𝓝 x] fun _ ↦ c := by
    by_cases h : R ≤ ‖x‖
    · have h' : 2 * R < ‖x‖ :=
        lt_of_not_ge fun h' ↦ hx (mem_annulus.mpr ⟨h,h'⟩)
      exact ⟨0, (continuous_norm.continuousAt.eventually (lt_mem_nhds h')).mono
        fun _ hy ↦ cutoffR_zero hR (le_of_lt hy)⟩
    · have h' := lt_of_not_ge h
      exact ⟨1, (continuous_norm.continuousAt.eventually (gt_mem_nhds h')).mono
        fun _ hy ↦ cutoff_scaled_one hR (le_of_lt hy)⟩
  obtain ⟨c,hc⟩ := h
  ext j
  simp [classicalGradient, hc.fderiv_eq, fderiv_const_apply]

/-- The actual essential supremum of the unscaled gradient. -/
def cutoffGradientBound :=
  (eLpNorm (classicalGradient (cutoff : Domain 3 → ℝ)) ∞ volume).toReal

theorem cutoffGradientBound_nonneg : 0 ≤ cutoffGradientBound := ENNReal.toReal_nonneg

theorem cutoff_gradient_bound (x : Domain 3) :
    ‖classicalGradient cutoff x‖ ≤ cutoffGradientBound := by
  let G := classicalGradient (cutoff : Domain 3 → ℝ)
  have hc : Continuous G := classicalGradient_continuous (cutoff_smooth.of_le (by simp))
  have hm : MemLp G ∞ := classicalGradient_memLp (cutoff_smooth.of_le (by simp)) cutoff_compact _
  have ha : ∀ᵐ x ∂volume, ‖G x‖ ≤ cutoffGradientBound := by
    filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := G)] with y hy
    rw [← toReal_enorm]
    rw [← eLpNorm_exponent_top] at hy
    exact ENNReal.toReal_mono hm.2.ne hy
  have hh := Measure.dense_of_ae ha x
  rwa [(isClosed_le hc.norm continuous_const).closure_eq] at hh

theorem cutoffR_gradient_bound (hR : 0 < R) (x : Domain 3) :
    ‖classicalGradient (cutoffR R) x‖ ≤ R⁻¹ * cutoffGradientBound := by
  rw [cutoffR_gradient, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (cutoff_gradient_bound _) (by positivity)

/-- The constant `Cχ` in the annulus estimate. -/
def cutoffConstant := cutoffGradientBound * (28 * π / 3) ^ (1 / 3 : ℝ)

theorem cutoffR_gradient_L3 (hR : 0 < R) :
    eLpNorm (classicalGradient (cutoffR R)) 3 volume ≤ ENNReal.ofReal cutoffConstant := by
  have hb := cutoffGradientBound_nonneg
  calc
    _ ≤ eLpNorm ((annulus R).indicator (fun _ ↦ R⁻¹ * cutoffGradientBound)) 3 volume := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ annulus R
      · rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
        exact cutoffR_gradient_bound hR _
      · rw [indicator_of_notMem hx, cutoffR_gradient_off hR hx, norm_zero, norm_zero]
    _ = _ := by
      rw [eLpNorm_indicator_const (annulus_measurable R) (by norm_num) (by finiteness),
        Real.enorm_of_nonneg (by positivity), annulus_volume hR, ENNReal.toReal_ofNat,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        show (1 / 3 : ℝ) = (↑(3 : ℕ) : ℝ)⁻¹ by norm_num,
        ENNReal.pow_rpow_inv_natCast (by decide), ENNReal.ofReal_rpow_of_nonneg
          (by positivity) (by positivity), ← ENNReal.ofReal_mul hR.le,
        ← ENNReal.ofReal_mul (by positivity)]
      unfold cutoffConstant
      congr 1
      norm_num
      field_simp

variable {E : Type*} [NormedAddCommGroup E] {f : Domain 3 → E}

/-- Every restricted tail tends to zero, including the annulus and
the complement of the ball. No monotonicity of the sets is needed. -/
theorem tendsto_eLpNorm_tail {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ⊤)
    (hf : MemLp f p) (S : ℝ → Set (Domain 3)) (hm : ∀ R, MeasurableSet (S R))
    (hs : ∀ R, ∀ x ∈ S R, R ≤ ‖x‖) :
    Tendsto (fun R ↦ eLpNorm f p (volume.restrict (S R))) atTop (𝓝 0) := by
  let g := fun x ↦ ‖f x‖ₑ ^ p.toReal
  have hg : AEMeasurable g volume := hf.1.enorm.pow_const _
  have h := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := volume) (l := atTop) (F := fun R ↦ (S R).indicator g) (f := fun _ ↦ 0) g
    (Eventually.of_forall fun R ↦ hg.indicator (hm R))
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ indicator_le_self' (fun _ _ ↦ zero_le) _)
    ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hp).mp hf.2).ne
    (Eventually.of_forall fun x ↦ EventuallyEq.tendsto ((eventually_gt_atTop ‖x‖).mono
      fun _ hR ↦ indicator_of_notMem (fun hx ↦ hR.not_ge (hs _ x hx)) _))
  simp_rw [lintegral_indicator (hm _), lintegral_zero] at h
  have h' := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp h
  rw [ENNReal.zero_rpow_of_pos (by have := ENNReal.toReal_pos hp₀ hp; positivity)] at h'
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp]
  exact h'

variable [NormedSpace ℝ E]

/-- The extra tuple in the weak derivative of `cutoffR R • f`. -/
def cutoffError (R : ℝ) (f : Domain 3 → E) (x : Domain 3) : Gradient 3 E :=
  WithLp.toLp 2 fun j ↦ classicalGradient (cutoffR R) x j • f x

theorem norm_cutoffError (R : ℝ) (f : Domain 3 → E) (x : Domain 3) :
    ‖cutoffError R f x‖ = ‖classicalGradient (cutoffR R) x‖ * ‖f x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [gradient_norm_sq, mul_pow, gradient_norm_sq, Finset.sum_mul]
  simp only [cutoffError, PiLp.toLp_apply, norm_smul, mul_pow]

theorem cutoffError_off (hR : 0 < R) (f : Domain 3 → E) {x : Domain 3} (hx : x ∉ annulus R) :
    cutoffError R f x = 0 := by
  rw [← norm_eq_zero, norm_cutoffError, cutoffR_gradient_off hR hx, norm_zero, zero_mul]

theorem cutoffError_bound (hR : 0 < R) (hf : MemLp f 6) :
    eLpNorm (cutoffError R f) 2 volume ≤
      ENNReal.ofReal cutoffConstant * eLpNorm f 6 (volume.restrict (annulus R)) := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  let a := fun x ↦ ‖classicalGradient (cutoffR R) x‖
  let b := (annulus R).indicator f
  have ha : Continuous a :=
    (classicalGradient_continuous ((cutoffR_smooth R).of_le (by simp))).norm
  have hb : AEStronglyMeasurable b volume := hf.1.indicator (annulus_measurable _)
  have he : eLpNorm (cutoffError R f) 2 volume = eLpNorm (a • b) 2 volume := by
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun x ↦ ?_)
    change _ = ‖a x • b x‖
    rw [norm_smul]
    by_cases hx : x ∈ annulus R
    · simp [norm_cutoffError, a, b, hx]
    · simp [cutoffError_off hR f hx, b, hx]
  rw [he, ← eLpNorm_indicator_eq_eLpNorm_restrict (annulus_measurable _)]
  apply (eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) hb ha.aestronglyMeasurable).trans
  unfold a
  rw [eLpNorm_norm]
  exact mul_le_mul_left (cutoffR_gradient_L3 hR) _

theorem cutoffError_tendsto (hf : MemLp f 6) :
    Tendsto (fun R ↦ eLpNorm (cutoffError R f) 2 volume) atTop (𝓝 0) := by
  have h := tendsto_eLpNorm_tail (by norm_num) (by finiteness) hf annulus annulus_measurable
    (fun _ _ hx ↦ (mem_annulus.mp hx).1)
  have he := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal cutoffConstant) h
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ ↦ zero_le)
    ((eventually_gt_atTop 0).mono fun _ hR ↦ cutoffError_bound hR hf)

/-- The weaker size assumption in part (c). -/
def radialQuotient (f : Domain 3 → E) (x : Domain 3) : E :=
  (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • f x

theorem norm_le_radialQuotient (hR : 1 ≤ R) {x : Domain 3} (hx : ‖x‖ ≤ 2 * R)
    (f : Domain 3 → E) :
    ‖f x‖ ≤ √5 * R * ‖radialQuotient f x‖ := by
  let w := Real.sqrt (1 + ‖x‖ ^ 2)
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ √5 * R := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_le_sq₀ (norm_nonneg x) (by positivity : 0 ≤ 2 * R) |>.mpr hx]
  calc
    ‖f x‖ = w * ‖radialQuotient f x‖ := by
      change ‖f x‖ = w * ‖w⁻¹ • f x‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ hw.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hw' (norm_nonneg _)

theorem cutoffError_radial_bound (hR : 1 ≤ R) (f : Domain 3 → E) :
    eLpNorm (cutoffError R f) 2 volume ≤
      ENNReal.ofReal (√5 * cutoffGradientBound) *
        eLpNorm (radialQuotient f) 2 (volume.restrict (annulus R)) := by
  have hR' : 0 < R := by linarith
  have hb := cutoffGradientBound_nonneg
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (annulus_measurable _),
    ← Real.enorm_of_nonneg (by positivity), ← eLpNorm_const_smul]
  apply eLpNorm_mono
  intro x
  by_cases hx : x ∈ annulus R
  · rw [norm_cutoffError, Pi.smul_apply, indicator_of_mem hx, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul (cutoffR_gradient_bound hR' x)
      (norm_le_radialQuotient hR (mem_annulus.mp hx).2 f)
      (norm_nonneg _) (by positivity)).trans_eq
    field_simp
  · rw [cutoffError_off hR' f hx, norm_zero]
    exact norm_nonneg _

theorem cutoffError_radial_tendsto (hf : MemLp (radialQuotient f) 2) :
    Tendsto (fun R ↦ eLpNorm (cutoffError R f) 2 volume) atTop (𝓝 0) := by
  have h := tendsto_eLpNorm_tail (by norm_num) (by finiteness) hf annulus annulus_measurable
    (fun _ _ hx ↦ (mem_annulus.mp hx).1)
  have he := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (√5 * cutoffGradientBound)) h
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ ↦ zero_le)
    ((eventually_ge_atTop 1).mono fun _ hR ↦ cutoffError_radial_bound hR f)

end Curvature.Sobolev
