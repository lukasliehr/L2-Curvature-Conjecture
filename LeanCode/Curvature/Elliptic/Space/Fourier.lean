import Curvature.Elliptic.Space.Approximation
import Curvature.Elliptic.Space.Radial

/-!
# Frequency splitting for two homogeneous derivatives

Plancherel is applied to the full ordered gradient and then to its own
gradient. The pointwise identities therefore retain all nine entries.
-/

noncomputable section

open MeasureTheory Metric Set Filter FourierTransform
open scoped ENNReal Real Topology SchwartzMap LineDeriv ContDiff

namespace Curvature.Elliptic.Frequency

open Sobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {f : Field V}

theorem fourier_gradient (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (ξ : Point) (j : Index) :
    𝓕 (classicalGradient f) ξ j = (2 * π * Complex.I) • (ξ j • 𝓕 f ξ) := by
  let L := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Index ↦ V) j
  let φ : 𝓢(Point,V) := hk.toSchwartzMap hf
  have hc := (classicalGradient_smooth hf).continuous
  have hi : Integrable (classicalGradient f) := hc.integrable_of_hasCompactSupport (classicalGradient_compact hk)
  change L (𝓕 (classicalGradient f) ξ) = _
  rw [fourier_integral, ← L.integral_comp_comm (integrable_kernel_smul hi _ _)]
  simp_rw [map_smul]
  have h := schwartz_derivative φ j ξ
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, fourier_integral] at h
  simp_rw [SchwartzMap.lineDerivOp_apply_eq_fderiv] at h
  exact h

theorem fourier_gradient_norm (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (ξ : Point) :
    ‖𝓕 (classicalGradient f) ξ‖ = 2 * π * ‖ξ‖ * ‖𝓕 f ξ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [form_sq, mul_pow, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [fourier_gradient hf hk]
  simp [norm_smul, mul_pow, Real.norm_eq_abs]
  ring

theorem pl_norm (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  have hm : MemLp f 2 := hf.continuous.memLp_of_hasCompactSupport hk
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hk
  rw [← eLpNorm_congr_ae (fourier_representatives hi hm).2.2.1, ← Lp.enorm_def,
    ← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm, Lp.enorm_toLp]

theorem inversion_bound (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (x : Point) :
    ‖f x‖ₑ ≤ ∫⁻ ξ, ‖𝓕 f ξ‖ₑ := by
  let φ : 𝓢(Point,V) := hk.toSchwartzMap hf
  have he : f x = ∫ ξ, kernel (2 * π) ξ x • 𝓕 f ξ := by
    have h := congrArg (fun u : 𝓢(Point,V) ↦ u x) (schwartz_inverse φ).1
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, fourierInv_integral] at h
    exact h.symm
  rw [he]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun ξ ↦ ?_)
  rw [← ofReal_norm,norm_smul,norm_kernel,one_mul,ofReal_norm]

omit [CompleteSpace V] in
theorem piece_bound {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {w : Field W} (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w)
    {K : Set Point} {a : Field ℝ} {M b : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ M)
    (ha : Measurable a)
    (hh : (∫⁻ ξ in K, ENNReal.ofReal (a ξ) ^ (2 : ℝ)) = ENNReal.ofReal M)
    (he : ∀ ξ ≠ (0 : Point), ‖𝓕 f ξ‖ = b * (a ξ * ‖𝓕 w ξ‖))
    (ha' : ∀ ξ, 0 ≤ a ξ) :
    (∫⁻ ξ in K, ‖𝓕 f ξ‖ₑ) ≤ ENNReal.ofReal (b * √M) * eLpNorm w 2 volume := by
  have hc : Continuous (𝓕 w) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (hw.continuous.integrable_of_hasCompactSupport hk)
  have he' : (∫⁻ ξ in K, ‖𝓕 f ξ‖ₑ) = ENNReal.ofReal b *
      ∫⁻ ξ in K, ENNReal.ofReal (a ξ) * ‖𝓕 w ξ‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    have hn : ∀ᵐ ξ ∂volume.restrict K, ξ ≠ 0 := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn] with ξ hξ
    rw [← ofReal_norm, he ξ hξ, ENNReal.ofReal_mul hb, ENNReal.ofReal_mul (ha' ξ), ofReal_norm]
  rw [he', ENNReal.ofReal_mul hb, mul_assoc]
  apply mul_le_mul_right
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict K)
    Real.HolderConjugate.two_two ha.ennreal_ofReal.aemeasurable hc.enorm.measurable.aemeasurable
  rw [hh, ENNReal.ofReal_rpow_of_nonneg hm (by norm_num), ← Real.sqrt_eq_rpow] at h
  apply h.trans
  apply mul_le_mul_right
  rw [← pl_norm hw hk]
  apply le_trans _ (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := K)))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]

theorem split_bound (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (x : Point)
    {R : ℝ} (hR : 0 < R) :
    ‖f x‖ₑ ≤ ENNReal.ofReal ((2 * π)⁻¹ * √(4 * π * R)) * eLpNorm (classicalGradient f) 2 volume +
      ENNReal.ofReal (((2 * π) ^ 2)⁻¹ * √(4 * π / R)) * eLpNorm (classicalHessian f) 2 volume := by
  apply (inversion_bound hf hk x).trans
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : Point)) (ε := R))]
  have hg := classicalGradient_smooth hf
  have hc := classicalGradient_compact hk
  apply add_le_add
  · apply piece_bound hg hc (by positivity) (by positivity) (by fun_prop) (near_radius hR)
    · intro ξ hξ
      rw [fourier_gradient_norm hf hk]
      have h := norm_pos_iff.mpr hξ
      field_simp
    · intro ξ
      positivity
  · apply piece_bound (classicalGradient_smooth hg) (classicalGradient_compact hc)
      (by positivity) (by positivity) (by fun_prop) (far_radius hR)
    · intro ξ hξ
      rw [fourier_gradient_norm hg hc,fourier_gradient_norm hf hk]
      have h := norm_pos_iff.mpr hξ
      field_simp
    · intro ξ
      positivity

end Curvature.Elliptic.Frequency
