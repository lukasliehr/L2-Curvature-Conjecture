import Curvature.Elliptic.LocalBackground.Interval
import Curvature.Measure.Dilation
import Curvature.Measure.Holder
import Curvature.Fourier.Background.MeasureRules

/-!
# Euclidean volume, interval derivatives and integration

For `st:harnack:background` (1), use `dilationEquiv`, `dilationEquivCompletion`,
`dilation_image`, `dilation_image_completion`, `integral_restrict_completion`
and `lintegral_restrict_completion`. Item (3) uses `interval_calculus` and
the chain formula below. For (5), `Wave.finite_measure_decomposition`
supplies s-finiteness and `Wave.product_integrals` and `Fourier.tonelli`
give both integration orders. The L² estimate below and its conjugate
exponent form are shared with `st:green:background`.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Curvature.Elliptic.LocalBackground

theorem scalar_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → ℝ} {x : E} {ψ : ℝ → ℝ} (ho : IsOpen U) (hx : x ∈ U)
    (hf : DifferentiableOn ℝ f U) (hψ : DifferentiableAt ℝ ψ (f x)) :
    HasFDerivAt (ψ ∘ f) (deriv ψ (f x) • fderiv ℝ f x) x :=
  hψ.hasDerivAt.comp_hasFDerivAt x (hf.differentiableAt (ho.mem_nhds hx)).hasFDerivAt

/-- Restrictions and finite products may include empty sets. -/
theorem line_products {ι : Type*} [Fintype ι] (J : ι → Set ℝ) :
    SigmaFinite (volume : Measure ℝ) ∧ (∀ i, SigmaFinite (volume.restrict (J i))) ∧
      SigmaFinite (Measure.pi (fun i => volume.restrict (J i))) :=
  ⟨inferInstance,fun _ => inferInstance,inferInstance⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {p q : ℝ≥0∞}

/-- Hölder in the two real input norms, including either endpoint. -/
theorem holder_one (he : p⁻¹ + q⁻¹ = 1) (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (f*g) 1 μ ∧ eLpNorm (f*g) 1 μ ≤ eLpNorm f p μ * eLpNorm g q μ ∧
    (∫ x, |f x * g x| ∂μ) ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  obtain ⟨hm,hb,-,hn⟩ := holder_of_ae_le_mul (r := 1) (h := f*g)
    (by simpa using he) hf hg (hf.1.mul hg.1) zero_le_one
    (.of_forall fun x => by simp [norm_mul])
  rw [Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp, one_mul,
    eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hm.1] at hn
  exact ⟨hm,by simpa using hb,by simpa only [Real.norm_eq_abs,Pi.mul_apply] using hn⟩

theorem integral_cauchy_schwarz (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (f*g) μ ∧ (∫ x, |f x * g x| ∂μ) ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  obtain ⟨hm,-,hb⟩ := holder_one ENNReal.inv_two_add_inv_two hf hg
  exact ⟨memLp_one_iff_integrable.mp hm,hb⟩

theorem log_positive {s : ℝ} (hs : 1 < s) : 0 < Real.log s := Real.log_pos hs

end Curvature.Elliptic.LocalBackground
