import Curvature.Sobolev.Fourier

/-!
# Integral representatives of both unitary transforms

For `st:fourier:integral-plancherel`, test the unitary transform as a
tempered distribution. Fubini transfers the kernel to an integrable
Schwartz test. Test separation then identifies the two representatives.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped Real SchwartzMap ContDiff

namespace Curvature.Sobolev

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Equality as distributions on Schwartz tests determines any locally
integrable representative of an `L²` class. -/
theorem eq_ae_of_schwartz_integrals (g : Lp E 2 (volume : Measure V))
    {h : V → E} (hh : LocallyIntegrable h)
    (ht : ∀ φ : 𝓢(V, ℂ), (g : 𝓢'(V, E)) φ = ∫ x, φ x • h x) :
    (g : V → E) =ᵐ[volume] h := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp g).locallyIntegrable (by norm_num)) hh
  intro φ hd hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hd' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  simpa using ht (hc'.toSchwartzMap hd')

theorem fourier_class_eq_ae (g : Lp E 2 (volume : Measure V)) (hg : Integrable (g : V → E)) :
    (𝓕 g : Lp E 2 (volume : Measure V)) =ᵐ[volume] 𝓕 (g : V → E) := by
  have hc : Continuous (𝓕 (g : V → E)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  refine eq_ae_of_schwartz_integrals (𝓕 g) hc.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ V) Real.continuous_fourierChar continuous_inner φ.integrable hg

theorem fourierInv_class_eq_ae (g : Lp E 2 (volume : Measure V))
    (hg : Integrable (g : V → E)) :
    (𝓕⁻ g : Lp E 2 (volume : Measure V)) =ᵐ[volume] 𝓕⁻ (g : V → E) := by
  have hc : Continuous (𝓕 (g : V → E)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  have hc' : Continuous (𝓕⁻ (g : V → E)) := by
    rw [show 𝓕⁻ (g : V → E) = fun v ↦ 𝓕 (g : V → E) (-v) from
      funext <| Real.fourierInv_eq_fourier_neg _]
    exact hc.comp continuous_neg
  refine eq_ae_of_schwartz_integrals (𝓕⁻ g) hc'.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply, SchwartzMap.fourierInv_coe]
  have hflip : (-innerₗ V).flip = -innerₗ V := by
    ext x y
    simp [real_inner_comm]
  simpa only [hflip] using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (L := -innerₗ V) Real.continuous_fourierChar continuous_inner.neg φ.integrable hg

/-- `st:fourier:integral-plancherel`. Use a common representative in `L¹ ∩ L²`
and obtain both class identities. Absolute convergence, continuity and the
bounds by the `L¹` norm are in `Curvature.Sobolev.Fourier`. -/
theorem integral_plancherel {f : V → E} (hf : Integrable f) (hf₂ : MemLp f 2) :
    (𝓕 (hf₂.toLp f) : Lp E 2 (volume : Measure V)) =ᵐ[volume]
      (fun ξ ↦ ∫ x, kernel (-2 * π) x ξ • f x) ∧
    (𝓕⁻ (hf₂.toLp f) : Lp E 2 (volume : Measure V)) =ᵐ[volume]
      (fun ξ ↦ ∫ x, kernel (2 * π) x ξ • f x) := by
  have hg := hf.congr hf₂.coeFn_toLp.symm
  constructor
  · apply (fourier_class_eq_ae (hf₂.toLp f) hg).trans
    exact Filter.Eventually.of_forall fun ξ ↦
      (fourier_integral _ _).trans (kernel_integral_congr hf₂.coeFn_toLp _ ξ)
  · apply (fourierInv_class_eq_ae (hf₂.toLp f) hg).trans
    exact Filter.Eventually.of_forall fun ξ ↦
      (fourierInv_integral _ _).trans (kernel_integral_congr hf₂.coeFn_toLp _ ξ)

end Curvature.Sobolev
