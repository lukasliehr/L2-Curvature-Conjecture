import Curvature.Aggregation.ScalarSmoothing.Multiplier
import Curvature.Sobolev.HomogeneousConvolution.Plancherel

/-!
# The inequalities on one slice

For Lemma `opt:physical`. On a slice let `g` and `b_j` be of class `C¹` with compact support and let
`g_j` be the average of `g` at length `ℓ_j`. Plancherel gives
`∑_i‖∂_ig‖₂² = ∫(2π|ξ|)²|ĝ|² dξ`. The sum over the scales then yields
`∑_jℓ_j²‖Dg_j‖₂² ≤ C‖g‖₂²` and
`∑_j|∫b_j conj(g-g_j)| ≤ (∑_jℓ_j²‖Db_j‖₂²)^{1/2}(C‖g‖₂²)^{1/2}`. The maximal function gives
`‖max_j|g_j|‖₂² ≤ C‖g‖₂²`.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ContDiff Topology ENNReal RealInnerProductSpace Real ComplexConjugate
noncomputable section

namespace Curvature.Aggregation.ScalarSmoothing

open Angular (Space)
open SpectralSum (unitVec)

variable {f g h : Space → ℂ}

/-! ### Plancherel on a slice -/

theorem square_plancherel (hf₂ : MemLp f 2) (hf : Integrable f) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h := congrArg (· ^ 2) (Extension.Radial.Dyadic.integral_fourier_norm hf₂ hf)
  have h₁ := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := 𝓕 f) (μ := volume) two_ne_zero
  have h₂ := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := f) (μ := volume) two_ne_zero
  norm_num at h₁ h₂
  rw [← h₁,← h₂]
  exact h

theorem pairing_plancherel (hf₂ : MemLp f 2) (hf : Integrable f) (hh₂ : MemLp h 2)
    (hh : Integrable h) : ∫ x, f x * conj (h x) = ∫ ξ, 𝓕 f ξ * conj (𝓕 h ξ) := by
  have h₁ := Lp.inner_fourier_eq (hh₂.toLp h) (hf₂.toLp f)
  rw [L2.inner_def,L2.inner_def] at h₁
  refine Eq.trans (integral_congr_ae ?_) (h₁.symm.trans (integral_congr_ae ?_))
  · filter_upwards [hh₂.coeFn_toLp,hf₂.coeFn_toLp] with x hx hy
    rw [RCLike.inner_apply,hx,hy]
  · filter_upwards [Extension.Radial.Dyadic.integral_fourier_ae hh₂ hh,
      Extension.Radial.Dyadic.integral_fourier_ae hf₂ hf] with ξ hx hy
    rw [RCLike.inner_apply,hx,hy]

/-- `𝓕(∂_vg)(ξ) = 2πi (v·ξ) ĝ(ξ)` in absolute value. -/
theorem fourier_partial (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v ξ : Space) :
    ‖𝓕 (fun x => fderiv ℝ g x v) ξ‖ = 2 * π * |⟪v,ξ⟫| * ‖𝓕 g ξ‖ := by
  have hd : Integrable (fderiv ℝ g) :=
    (hg.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))
  have h₁ := Real.fourier_fderiv (hg.continuous.integrable_of_hasCompactSupport hc)
    (hg.differentiable one_ne_zero) hd
  have h₂ := congrFun h₁ ξ
  have h₃ := congrArg (fun L : Space →L[ℝ] ℂ => ‖L v‖) h₂
  rw [← Real.fourier_continuousLinearMap_apply hd]
  refine h₃.trans ?_
  rw [VectorFourier.fourierSMulRight_apply,norm_smul,norm_smul]
  have h₄ : ‖-(2 * (π : ℂ) * Complex.I)‖ = 2 * π := by
    rw [norm_neg,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  have h₅ : ‖(-innerSL ℝ) ξ v‖ = |⟪v,ξ⟫| := by
    rw [neg_apply,neg_apply,norm_neg,innerSL_apply_apply,
      real_inner_comm,Real.norm_eq_abs]
  rw [h₄,h₅,← mul_assoc]

/-- `∑_i‖∂_ig‖₂² = ∫(2π|ξ|)²|ĝ|² dξ`. -/
theorem slope_plancherel (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫⁻ x, ∑ i, ‖fderiv ℝ g x (unitVec i)‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ 2 * ‖𝓕 g ξ‖ ^ 2) := by
  have hd (i : Fin 3) : Continuous fun x => fderiv ℝ g x (unitVec i) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs (i : Fin 3) : HasCompactSupport fun x => fderiv ℝ g x (unitVec i) :=
    hc.fderiv_apply (𝕜 := ℝ) (unitVec i)
  have hi (i : Fin 3) : Integrable fun x => fderiv ℝ g x (unitVec i) :=
    (hd i).integrable_of_hasCompactSupport (hs i)
  have hF (i : Fin 3) : Continuous (𝓕 fun x => fderiv ℝ g x (unitVec i)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hi i)
  rw [lintegral_finsetSum _ fun i _ => ((hd i).enorm.measurable.pow_const 2)]
  rw [Finset.sum_congr rfl fun i _ => (square_plancherel
    ((hd i).memLp_of_hasCompactSupport (hs i)) (hi i)).symm,
    ← lintegral_finsetSum _ fun i _ => ((hF i).enorm.measurable.pow_const 2)]
  refine lintegral_congr fun ξ => ?_
  have h₁ (i : Fin 3) : ‖𝓕 (fun x => fderiv ℝ g x (unitVec i)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * π) ^ 2 * (ξ i) ^ 2 * ‖𝓕 g ξ‖ ^ 2) := by
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),fourier_partial hg hc]
    have h : ⟪unitVec i,ξ⟫ = ξ i := by simp [EuclideanSpace.inner_single_left]
    rw [h,mul_pow,mul_pow,sq_abs]
  rw [Finset.sum_congr rfl fun i _ => h₁ i,← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  congr 1
  rw [← Finset.sum_mul,← Finset.mul_sum,mul_pow (2 * π) ‖ξ‖,EuclideanSpace.real_norm_sq_eq]

/-- `ℓ²∑_i‖∂_ig‖₂² = ∫(2πℓ|ξ|)²|ĝ|² dξ`. -/
theorem scaled_slope (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (j : ℕ) :
    ENNReal.ofReal (len j ^ 2) * ∫⁻ x, ∑ i, ‖fderiv ℝ g x (unitVec i)‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal ((2 * π * ‖len j • ξ‖) ^ 2 * ‖𝓕 g ξ‖ ^ 2) := by
  rw [slope_plancherel hg hc,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _),norm_smul,Real.norm_of_nonneg (len_pos j).le]
  congr 1
  ring

theorem fourier_continuous (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

theorem fourier_difference (hf : Integrable f) (hh : Integrable h) (ξ : Space) :
    𝓕 (fun x => f x - h x) ξ = 𝓕 f ξ - 𝓕 h ξ := by
  rw [Real.fourier_eq,Real.fourier_eq,Real.fourier_eq,← integral_sub
    ((Real.fourierIntegral_convergent_iff ξ).mpr hf)
    ((Real.fourierIntegral_convergent_iff ξ).mpr hh)]
  exact integral_congr_ae (Eventually.of_forall fun x => smul_sub _ _ _)

/-! ### The average on a slice -/

namespace Kernel

variable (K : Kernel) {r : ℝ}

theorem slice_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Space → E}
    (hg : Continuous g) : Continuous (K.slice r g) := by
  have hφ := K.smooth.continuous
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (isCompact_closedBall (0 : Space) 1) (Continuous.continuousOn (by fun_prop)) fun x z _ hz => ?_)
  rw [K.support z (by simpa using hz),zero_smul]

theorem slice_smooth (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ContDiff ℝ 1 (K.slice r g) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (K.slice_hasFDerivAt hg hc x).differentiableAt,?_⟩
  have h : fderiv ℝ (K.slice r g) = K.slice r (fderiv ℝ g) :=
    funext fun x => (K.slice_hasFDerivAt hg hc x).fderiv
  rw [h]
  exact K.slice_continuous (hg.continuous_fderiv one_ne_zero)

theorem slice_hasCompactSupport (hc : HasCompactSupport g) (hr : r ∈ Icc (0 : ℝ) 1) :
    HasCompactSupport (K.slice r g) := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Space)
  have h (x : Space) (hx : R < ‖x‖) : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have := mem_closedBall_zero_iff.mp (hR h)
    exact hx.not_ge this
  exact HasCompactSupport.intro (isCompact_closedBall (0 : Space) (R + 1)) fun x hx =>
    K.slice_support h hr (by simpa using hx)

theorem len_mem (j : ℕ) : len j ∈ Icc (0 : ℝ) 1 := ⟨(len_pos j).le,len_le_one j⟩

theorem multiplier_continuous : Continuous K.multiplier :=
  fourier_continuous (K.integrable.ofReal (𝕜 := ℂ))

/-- The weights of the scales at one frequency. -/
def weight (j : ℕ) (ξ : Space) : ℝ := 2 * π * ‖len j • ξ‖

theorem weight_nonneg (j : ℕ) (ξ : Space) : 0 ≤ weight j ξ := by unfold weight; positivity

theorem weight_continuous (j : ℕ) : Continuous (weight j) := by unfold weight; fun_prop

/-- `C` bounds the sum over the scales of Lemma `opt:physical`. -/
def ScaleBound (C : ℝ) : Prop := ∀ (n : ℕ) (ξ : Space), ∑ j ∈ Finset.range n,
  (weight j ξ ^ 2 * ‖K.multiplier (len j • ξ)‖ ^ 2 +
    (weight j ξ)⁻¹ ^ 2 * ‖1 - K.multiplier (len j • ξ)‖ ^ 2) ≤ C

variable {K} {C : ℝ}

theorem ScaleBound.first (h : K.ScaleBound C) (n : ℕ) (ξ : Space) :
    ∑ j ∈ Finset.range n, weight j ξ ^ 2 * ‖K.multiplier (len j • ξ)‖ ^ 2 ≤ C :=
  (Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (by positivity)).trans (h n ξ)

theorem ScaleBound.second (h : K.ScaleBound C) (n : ℕ) (ξ : Space) :
    ∑ j ∈ Finset.range n, (weight j ξ)⁻¹ ^ 2 * ‖1 - K.multiplier (len j • ξ)‖ ^ 2 ≤ C :=
  (Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (by positivity)).trans (h n ξ)

/-- Cauchy--Schwarz over the scales at one frequency. -/
theorem ScaleBound.cauchy (h : K.ScaleBound C) (hC : 0 ≤ C) (n : ℕ) (ξ : Space) (β : ℕ → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∑ j ∈ Finset.range n, β j * ‖1 - K.multiplier (len j • ξ)‖ * γ ≤
      √(∑ j ∈ Finset.range n, weight j ξ ^ 2 * β j ^ 2) * √(C * γ ^ 2) := by
  have h₁ (j : ℕ) : β j * ‖1 - K.multiplier (len j • ξ)‖ =
      weight j ξ * β j * ((weight j ξ)⁻¹ * ‖1 - K.multiplier (len j • ξ)‖) := by
    rcases eq_or_ne (weight j ξ) 0 with h | h
    · have h₂ := K.one_sub_multiplier (len j • ξ)
      change _ ≤ weight j ξ ^ 2 / 2 at h₂
      rw [h] at h₂
      have h₃ : ‖1 - K.multiplier (len j • ξ)‖ = 0 :=
        le_antisymm (h₂.trans (by norm_num)) (norm_nonneg _)
      rw [h₃,mul_zero,mul_zero,mul_zero]
    · field_simp
  rw [← Finset.sum_mul,Finset.sum_congr rfl fun j _ => h₁ j,Real.sqrt_mul hC,Real.sqrt_sq hγ,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_) hγ
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h.second n ξ)) (Real.sqrt_nonneg _)

variable (K)

theorem exists_scaleBound : ∃ C : ℝ, 0 ≤ C ∧ K.ScaleBound C := K.scale_sum

variable {K}

theorem square_scaled (hC : 0 ≤ C) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ENNReal.ofReal C * ∫⁻ x, ‖g x‖ₑ ^ 2 = ∫⁻ ξ, ENNReal.ofReal (C * ‖𝓕 g ξ‖ ^ 2) := by
  rw [← square_plancherel (hg.continuous.memLp_of_hasCompactSupport hc)
    (hg.continuous.integrable_of_hasCompactSupport hc),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [ENNReal.ofReal_mul hC,← ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _)]

/-- `∑_jℓ_j²‖Dg_j‖₂² ≤ C‖g‖₂²` on a slice. -/
theorem ScaleBound.slope (h : K.ScaleBound C) (hC : 0 ≤ C) (n : ℕ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : ∑ j ∈ Finset.range n, ENNReal.ofReal (len j ^ 2) *
      ∫⁻ x, ∑ i, ‖fderiv ℝ (K.slice (len j) g) x (unitVec i)‖ₑ ^ 2 ≤
        ENNReal.ofReal C * ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  have hF := fourier_continuous (hg.continuous.integrable_of_hasCompactSupport hc (μ := volume))
  have hm := K.multiplier_continuous
  have h₁ (j : ℕ) : ENNReal.ofReal (len j ^ 2) *
      ∫⁻ x, ∑ i, ‖fderiv ℝ (K.slice (len j) g) x (unitVec i)‖ₑ ^ 2 =
        ∫⁻ ξ, ENNReal.ofReal (weight j ξ ^ 2 * ‖K.multiplier (len j • ξ)‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2) := by
    rw [scaled_slope (K.slice_smooth hg hc) (K.slice_hasCompactSupport hc (len_mem j)) j]
    refine lintegral_congr fun ξ => ?_
    change ENNReal.ofReal (weight j ξ ^ 2 * _) = _
    rw [K.fourier_slice hg.continuous hc,norm_mul,mul_pow,← mul_assoc]
  have h₂ (j : ℕ) : Measurable fun ξ =>
      ENNReal.ofReal (weight j ξ ^ 2 * ‖K.multiplier (len j • ξ)‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2) := by
    have hw := weight_continuous j
    exact ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  rw [square_scaled hC hg hc,Finset.sum_congr rfl fun j _ => h₁ j,
    ← lintegral_finsetSum _ fun j _ => h₂ j]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity,← Finset.sum_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h.first n ξ) (sq_nonneg _))

/-- The pairing of `b` with `g-g_j` in the frequency variable. -/
theorem pairing_le {b : Space → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b)
    (hg : Continuous g) (hc : HasCompactSupport g) (j : ℕ) :
    ‖∫ x, b x * conj (g x - K.slice (len j) g x)‖ₑ ≤
      ∫⁻ ξ, ENNReal.ofReal (‖𝓕 b ξ‖ * ‖1 - K.multiplier (len j • ξ)‖ * ‖𝓕 g ξ‖) := by
  have hsc : Continuous (K.slice (len j) g) := K.slice_continuous hg
  have hss := K.slice_hasCompactSupport hc (len_mem j)
  have hi := hg.integrable_of_hasCompactSupport hc (μ := volume)
  have hsi := hsc.integrable_of_hasCompactSupport hss (μ := volume)
  rw [pairing_plancherel (h := fun x => g x - K.slice (len j) g x)
    (hb.memLp_of_hasCompactSupport hbc)
    (hb.integrable_of_hasCompactSupport hbc)
    ((hg.memLp_of_hasCompactSupport hc).sub (hsc.memLp_of_hasCompactSupport hss)) (hi.sub hsi)]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun ξ => ?_)
  have h : 𝓕 g ξ - K.multiplier (len j • ξ) * 𝓕 g ξ =
    (1 - K.multiplier (len j • ξ)) * 𝓕 g ξ := by ring
  rw [fourier_difference hi hsi,K.fourier_slice hg hc,h,← ofReal_norm,norm_mul,RCLike.norm_conj,
    norm_mul,mul_assoc]

/-- `∑_j|∫b_j conj(g-g_j)| ≤ (∑_jℓ_j²‖Db_j‖₂²)^{1/2}(C‖g‖₂²)^{1/2}` on a slice. -/
theorem ScaleBound.pairing (h : K.ScaleBound C) (hC : 0 ≤ C) (n : ℕ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) {b : ℕ → Space → ℂ}
    (hb : ∀ j ∈ Finset.range n, ContDiff ℝ 1 (b j) ∧ HasCompactSupport (b j)) :
    ∑ j ∈ Finset.range n, ‖∫ x, b j x * conj (g x - K.slice (len j) g x)‖ₑ ≤
      (∑ j ∈ Finset.range n, ENNReal.ofReal (len j ^ 2) *
        ∫⁻ x, ∑ i, ‖fderiv ℝ (b j) x (unitVec i)‖ₑ ^ 2) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal C * ∫⁻ x, ‖g x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hF := fourier_continuous (hg.continuous.integrable_of_hasCompactSupport hc (μ := volume))
  have hm := K.multiplier_continuous
  have hB (j) (hj : j ∈ Finset.range n) : Continuous (𝓕 (b j)) :=
    fourier_continuous ((hb j hj).1.continuous.integrable_of_hasCompactSupport (hb j hj).2)
  have h₁ (j) (hj : j ∈ Finset.range n) : Measurable fun ξ =>
      ENNReal.ofReal (‖𝓕 (b j) ξ‖ * ‖1 - K.multiplier (len j • ξ)‖ * ‖𝓕 g ξ‖) := by
    have := hB j hj
    exact ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  have h₂ (j) (hj : j ∈ Finset.range n) : Measurable fun ξ =>
      ENNReal.ofReal (weight j ξ ^ 2 * ‖𝓕 (b j) ξ‖ ^ 2) := by
    have := hB j hj
    have hw := weight_continuous j
    exact ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  have h₃ : Measurable fun ξ => ENNReal.ofReal (C * ‖𝓕 g ξ‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  have h₄ (j) (hj : j ∈ Finset.range n) : ENNReal.ofReal (len j ^ 2) *
      ∫⁻ x, ∑ i, ‖fderiv ℝ (b j) x (unitVec i)‖ₑ ^ 2 =
        ∫⁻ ξ, ENNReal.ofReal (weight j ξ ^ 2 * ‖𝓕 (b j) ξ‖ ^ 2) :=
    scaled_slope (hb j hj).1 (hb j hj).2 j
  refine (Finset.sum_le_sum fun j hj => pairing_le (hb j hj).1.continuous (hb j hj).2
    hg.continuous hc j).trans ?_
  rw [square_scaled hC hg hc,Finset.sum_congr rfl h₄,← lintegral_finsetSum _ h₁,
    ← lintegral_finsetSum _ h₂]
  refine (lintegral_mono fun ξ => ?_).trans (ENNReal.lintegral_mul_norm_pow_le
    (Finset.measurable_fun_sum _ h₂).aemeasurable h₃.aemeasurable (by norm_num) (by norm_num)
    (by norm_num))
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity,
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun j _ => by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (h.cauchy hC n ξ (fun j => ‖𝓕 (b j) ξ‖) (norm_nonneg _))

variable (K)

/-- The maximum of the averages is bounded in `L²` by the maximal function. -/
theorem slice_maximal : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g : Space → ℂ), Continuous g →
    HasCompactSupport g → ∫⁻ x, (⨆ j ∈ Finset.range n, ‖K.slice (len j) g x‖ₑ) ^ 2 ≤
      ENNReal.ofReal C * ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  let A := K.maximalFactor
  let B := Strichartz.maximalCost (Module.finrank ℝ Space) 2
  refine ⟨(A * B) ^ 2,sq_nonneg _,fun n g hg hc => ?_⟩
  have hsq (f : Space → ℝ≥0∞) : ∫⁻ x, f x ^ 2 = eLpNorm f 2 volume ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := f) (μ := volume) two_ne_zero
    norm_num at h
    exact h.symm
  have hsq' : ∫⁻ x, ‖g x‖ₑ ^ 2 = eLpNorm g 2 volume ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := g) (μ := volume) two_ne_zero
    norm_num at h
    exact h.symm
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hM := (Strichartz.maximal_Lp (f := g) (p := 2) one_lt_two (by
    rw [h2]; exact hg.memLp_of_hasCompactSupport hc)).2.2.2
  rw [h2] at hM
  have hA : 0 ≤ A := K.maximalFactor_nonneg
  calc ∫⁻ x, (⨆ j ∈ Finset.range n, ‖K.slice (len j) g x‖ₑ) ^ 2
      ≤ ∫⁻ x, ENNReal.ofReal A ^ 2 * Strichartz.maximal g x ^ 2 := by
        refine lintegral_mono fun x => ?_
        rw [← mul_pow]
        exact pow_le_pow_left' (iSup₂_le fun j _ => K.slice_le_maximal hg (len_pos j) x) 2
    _ = ENNReal.ofReal A ^ 2 * eLpNorm (Strichartz.maximal g) 2 volume ^ 2 := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),hsq]
    _ ≤ ENNReal.ofReal A ^ 2 * (ENNReal.ofReal B * eLpNorm g 2 volume) ^ 2 := by gcongr
    _ = ENNReal.ofReal A ^ 2 * ENNReal.ofReal B ^ 2 * eLpNorm g 2 volume ^ 2 := by
        rw [mul_pow,mul_assoc]
    _ ≤ _ := by
        rw [hsq',← mul_pow,← ENNReal.ofReal_mul hA]
        refine mul_le_mul_left ?_ _
        rcases le_total 0 (A * B) with h | h
        · exact (ENNReal.ofReal_pow h 2).ge
        · rw [ENNReal.ofReal_of_nonpos h,zero_pow two_ne_zero]
          exact zero_le

end Kernel

end Curvature.Aggregation.ScalarSmoothing
