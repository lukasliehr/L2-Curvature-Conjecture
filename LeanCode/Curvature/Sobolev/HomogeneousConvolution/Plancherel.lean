import Curvature.Sobolev.HomogeneousConvolution.Local
import Curvature.Sobolev.HomogeneousConvolution.Multiplier

/-!
# L² limits of dyadic multipliers

For bounded-support L² data the function lies in L¹ as well. Young's
inequality supplies L² membership of the finite convolutions. Hence the
integral convolution theorem applies directly before Plancherel.
-/

noncomputable section

open MeasureTheory Filter Set FourierTransform
open scoped ENNReal Real SchwartzMap Topology ContDiff

namespace Curvature.Extension.Radial.Dyadic

open Sobolev

variable {K f u m : X → ℂ} {M : ℕ → X → ℂ} {C : ℝ}

theorem integral_fourier_ae (hf : MemLp f 2) (hi : Integrable f) :
    (𝓕 (hf.toLp f) : L2Class 3 ℂ) =ᵐ[volume] 𝓕 f :=
  (integral_plancherel hi hf).1.trans (Eventually.of_forall fun ξ ↦ (fourier_integral f ξ).symm)

theorem integral_fourier_memLp (hf : MemLp f 2) (hi : Integrable f) : MemLp (𝓕 f) 2 :=
  (Lp.memLp _).ae_eq (integral_fourier_ae hf hi)

theorem integral_fourier_norm (hf : MemLp f 2) (hi : Integrable f) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (integral_fourier_ae hf hi), ← Lp.enorm_def,
    ← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm, Lp.enorm_toLp]

theorem multiplier_mem (hu : MemLp u 2) (hm : Measurable m) (hb : ∀ x, ‖m x‖ ≤ C) :
    MemLp (m * u) 2 :=
  hu.of_le_mul (hm.aestronglyMeasurable.mul hu.1) (Eventually.of_forall fun x ↦ by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

private theorem multiplier_dominated (hu : MemLp u 2) (hC : 0 ≤ C)
    (hM : ∀ N, Measurable (M N)) (hm : Measurable m)
    (ht : ∀ ξ, Tendsto (fun n ↦ M n ξ) atTop (𝓝 (m ξ)))
    (hB : ∀ N ξ, ‖M N ξ‖ ≤ C) (hb : ∀ ξ, ‖m ξ‖ ≤ C) :
    Tendsto (fun N ↦ eLpNorm (M N * u - m * u) 2 volume) atTop (𝓝 0) := by
  let g := (2 * C) • u
  let v := fun N ↦ M N * u - m * u
  have hg : MemLp g 2 := hu.const_smul _
  have hv (N) : MemLp (v N) 2 :=
    (multiplier_mem hu (hM N) (hB N)).sub (multiplier_mem hu hm hb)
  have he (N : ℕ) (ξ : X) : ‖v N ξ‖ ≤ ‖g ξ‖ := by
    change ‖M N ξ * u ξ - m ξ * u ξ‖ ≤ ‖(2 * C) • u ξ‖
    rw [← sub_mul, norm_mul, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      ((add_le_add (hB N ξ) (hb ξ)).trans_eq (two_mul C).symm)) (norm_nonneg _)
  have hz (ξ : X) : Tendsto (fun N ↦ ‖v N ξ‖ₑ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) := by
    have ht' : Tendsto (fun N ↦ v N ξ) atTop (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr ((ht ξ).mul_const (u ξ))
    simpa only [Function.comp_def, ENNReal.toReal_ofNat, ENNReal.rpow_two, enorm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (ENNReal.continuous_rpow_const (y := (2 : ℝ≥0∞).toReal)).continuousAt.tendsto.comp
        (continuous_enorm.continuousAt.tendsto.comp ht')
  have hi := tendsto_lintegral_of_dominated_convergence' (μ := volume)
    (F := fun N ξ ↦ ‖v N ξ‖ₑ ^ (2 : ℝ≥0∞).toReal) (f := fun _ ↦ 0)
    (fun ξ ↦ ‖g ξ‖ₑ ^ (2 : ℝ≥0∞).toReal) (fun N ↦ (hv N).1.enorm.pow_const _)
    (fun N ↦ Eventually.of_forall fun ξ ↦ ENNReal.rpow_le_rpow
      (enorm_le_iff_norm_le.mpr (he N ξ)) ENNReal.toReal_nonneg)
    ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top).mp hg.2).ne
    (Eventually.of_forall hz)
  rw [lintegral_zero] at hi
  have hr := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).continuousAt.tendsto.comp hi
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hr
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  exact hr

theorem inverse_product_norm (hu : MemLp u 2) (hm : Measurable m)
    (hb : ∀ x, ‖m x‖ ≤ C) :
    eLpNorm ⇑(𝓕⁻ ((multiplier_mem hu hm hb).toLp _) : L2Class 3 ℂ) 2 volume ≤
      ENNReal.ofReal C * eLpNorm u 2 volume := by
  rw [← Lp.enorm_def, ← ofReal_norm, ← Lp.norm_fourier_eq,
    fourier_fourierInv_eq, ofReal_norm, Lp.enorm_toLp]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun ξ ↦ ?_) _
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)

theorem inverse_product_limit (hu : MemLp u 2) (hC : 0 ≤ C)
    (hM : ∀ N, Measurable (M N)) (hm : Measurable m)
    (ht : ∀ ξ, Tendsto (fun n ↦ M n ξ) atTop (𝓝 (m ξ)))
    (hB : ∀ N ξ, ‖M N ξ‖ ≤ C) (hb : ∀ ξ, ‖m ξ‖ ≤ C) :
    TendstoLocalL2 ⊤
      (fun N ↦ ⇑(𝓕⁻ ((multiplier_mem hu (hM N) (hB N)).toLp _) : L2Class 3 ℂ))
      atTop ⇑(𝓕⁻ ((multiplier_mem hu hm hb).toLp _) : L2Class 3 ℂ) := by
  have he := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ M n * u)
    (fun N ↦ multiplier_mem hu (hM N) (hB N)) (m * u) (multiplier_mem hu hm hb)).mpr
    (multiplier_dominated hu hC hM hm ht hB hb)
  apply TendstoLocalL2.of_global (Lp.memLp _)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
  exact continuous_fourierInv.continuousAt.tendsto.comp he

/-- The multiplier acts on the exact derivative of the convolution.
No classical regularity of the input is required. -/
theorem convolution_derivative (hf : MemLp f 2) (hi : Integrable f) (hK : Integrable K)
    (γ : MultiIndex 3) (he : ∀ ξ, m ξ = multiSymbol γ ξ * 𝓕 K ξ)
    (hv : MemLp (m * 𝓕 f) 2) :
    HasWeakPartial ⊤ γ (convolve K f) (𝓕⁻ (hv.toLp _) : L2Class 3 ℂ) := by
  have hw := (young_two hK hf).2.1
  have hwi : Integrable (convolve K f) :=
    hK.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hi
  have hh (ξ) : 𝓕 (convolve K f) ξ = 𝓕 K ξ * 𝓕 f ξ :=
    Real.fourier_mul_convolution_eq hK hi ξ
  refine HasWeakDeriv.congr ?_ (ae_restrict_of_ae hw.coeFn_toLp) EventuallyEq.rfl
  apply (weakPartial_fourier γ _ _).mpr
  rw [fourier_fourierInv_eq]
  filter_upwards [hv.coeFn_toLp, integral_fourier_ae hw hwi] with ξ hξ hξ'
  rw [hξ, Pi.mul_apply, he, hξ', hh, smul_eq_mul, mul_assoc]

end Curvature.Extension.Radial.Dyadic
