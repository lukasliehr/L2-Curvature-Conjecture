import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integral Fourier transform of an absolutely convergent convolution

Part 6, Lemma 31.15 (`st:fm033-1:convolution`). A pointwise bound on the
second input gives an integral at every point of the output space.
-/

open Filter MeasureTheory FourierTransform
open scoped Convolution

noncomputable section

namespace Curvature.Extension.Radial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def convolve (k f : V → ℂ) (x : V) : ℂ := ∫ y, k y * f (x - y)

theorem convolve_measurable {k f : V → ℂ} (hk : Measurable k) (hf : Measurable f) :
    Measurable (convolve k f) := by
  have H : StronglyMeasurable (fun z : V × V => k z.2 * f (z.1 - z.2)) :=
    ((hk.comp measurable_snd).mul (hf.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  exact (H.integral_prod_right' (ν := volume)).measurable

theorem convolve_section {k f : V → ℂ} (hk : Measurable k) (hf : Measurable f)
    (hi : Integrable k) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (x : V) :
    Integrable (fun y => k y * f (x - y)) ∧
      ‖convolve k f x‖ ≤ (∫ y, ‖k y‖) * C := by
  have hm : Measurable (fun y => k y * f (x - y)) :=
    hk.mul (hf.comp (measurable_const.sub measurable_id))
  have hb (y : V) : ‖k y * f (x - y)‖ ≤ ‖k y‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have he := (hi.norm.mul_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨he, (norm_integral_le_integral_norm _).trans ?_⟩
  rw [← integral_mul_const]
  exact integral_mono he.norm (hi.norm.mul_const C) hb

/-- Borel representative, absolute integrability in each section, both global
integrability conditions, and the pointwise Fourier product formula. -/
theorem fourier_convolution {k f : V → ℂ} (hk : Measurable k) (hf : Measurable f)
    (hki : Integrable k) (hfi : Integrable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    (∀ x, Integrable (fun y => k y * f (x - y))) ∧ Measurable (convolve k f) ∧
    Integrable (convolve k f) ∧ MemLp (convolve k f) 2 ∧
    ∀ ξ, 𝓕 (convolve k f) ξ = 𝓕 k ξ * 𝓕 f ξ := by
  have h := convolve_section hk hf hki hC
  have hi : Integrable (convolve k f) :=
    hki.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hfi
  refine ⟨fun x => (h x).1, convolve_measurable hk hf, hi, ?_,
    Real.fourier_mul_convolution_eq hki hfi⟩
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply (hi.norm.mul_const ((∫ y, ‖k y‖) * C)).mono'
    (hi.norm.aestronglyMeasurable.pow 2)
  filter_upwards with x
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_left (h x).2 (norm_nonneg _)

end Curvature.Extension.Radial
