import Curvature.Measure.Coarea.Polar.Metric
import Curvature.Measure.PolarIntegral

/-!
# Polar substitution with the induced sphere measure

`sc:coarea:polar`. By `round_volume`, the angular measure here is the
Riemannian volume induced from three-space. Keep the weight in the
integrand so that both orders use the ordinary positive-half-line
measure. The complex formulas include the Borel representatives of (C3).
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Coarea.Polar

open Angular

/-- Lebesgue measure on the positive half-line, as a measure on the line. -/
abbrev radial : Measure ℝ := volume.restrict (Ioi 0)

/-- The weighted integrand in Tonelli's theorem. -/
def weight (f : Space → ℝ≥0∞) (p : ℝ × Sphere) : ℝ≥0∞ :=
  ENNReal.ofReal (p.1 ^ 2) * f (p.1 • (p.2 : Space))

private theorem measurable_ray :
    Measurable (fun p : ℝ × Sphere => p.1 • (p.2 : Space)) :=
  (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable

theorem measurable_weight {f : Space → ℝ≥0∞} (hf : Measurable f) :
    Measurable (weight f) :=
  (measurable_fst.pow_const 2).ennreal_ofReal.mul (hf.comp measurable_ray)

theorem lintegral_weight {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ p, weight f p ∂radial.prod σ := by
  rw [lintegral_polar_three hf, lintegral_prod _ (measurable_weight hf).aemeasurable]
  apply lintegral_congr
  intro r
  exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-- Polar substitution for a nonnegative Borel function, in both
orders and with Borel measurability of each section integral. -/
theorem polar_nonneg {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = (∫⁻ r, ∫⁻ w, weight f (r, w) ∂σ ∂radial) ∧
    (∫⁻ x, f x) = (∫⁻ w, ∫⁻ r, weight f (r, w) ∂radial ∂σ) ∧
    Measurable (fun r => ∫⁻ w, weight f (r, w) ∂σ) ∧
    Measurable (fun w => ∫⁻ r, weight f (r, w) ∂radial) := by
  have hm := measurable_weight hf
  exact ⟨(lintegral_weight hf).trans (lintegral_prod _ hm.aemeasurable),
    (lintegral_weight hf).trans (lintegral_prod_symm _ hm.aemeasurable),
    hm.lintegral_prod_right', hm.lintegral_prod_left'⟩

section Sections

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

/-- The inner integrals in convention (C3). In particular the good
set is specified by the absolute integral of the given representative. -/
structure BorelSections (μ : Measure X) (ν : Measure Y) (F : X × Y → ℂ) : Prop where
  finite_borel : MeasurableSet {x | (∫⁻ y, ‖F (x, y)‖ₑ ∂ν) < ∞}
  finite_ae : ∀ᵐ x ∂μ, (∫⁻ y, ‖F (x, y)‖ₑ ∂ν) < ∞
  exceptional : ∀ x, (∫⁻ y, ‖F (x, y)‖ₑ ∂ν) = ∞ → (∫ y, F (x, y) ∂ν) = 0
  measurable : Measurable (fun x => ∫ y, F (x, y) ∂ν)
  integrable : Integrable (fun x => ∫ y, F (x, y) ∂ν) μ
  norm_bound : ∀ x, ‖∫ y, F (x, y) ∂ν‖ ≤ ∫ y, ‖F (x, y)‖ ∂ν
  absolute : Integrable (fun x => ∫ y, ‖F (x, y)‖ ∂ν) μ

theorem borelSections [SFinite μ] [SFinite ν] {F : X × Y → ℂ}
    (hm : Measurable F) (hi : Integrable F (μ.prod ν)) : BorelSections μ ν F where
  finite_borel := measurableSet_lt hm.enorm.lintegral_prod_right' measurable_const
  finite_ae := hi.prod_right_ae.mono fun _ hx => hasFiniteIntegral_iff_enorm.mp hx.2
  exceptional _ h := integral_undef fun hx =>
    (hasFiniteIntegral_iff_enorm.mp hx.2).ne h
  measurable := hm.stronglyMeasurable.integral_prod_right'.measurable
  integrable := hi.integral_prod_left
  norm_bound _ := norm_integral_le_integral_norm _
  absolute := hi.norm.integral_prod_left

end Sections

/-- The weighted integrand in Fubini's theorem. -/
def weighted (f : Space → ℂ) (p : ℝ × Sphere) : ℂ :=
  p.1 ^ 2 • f (p.1 • (p.2 : Space))

theorem measurable_weighted {f : Space → ℂ} (hf : Measurable f) :
    Measurable (weighted f) :=
  (measurable_fst.pow_const 2).smul (hf.comp measurable_ray)

theorem integrable_weighted {f : Space → ℂ} (hf : Measurable f)
    (hi : Integrable f volume) : Integrable (weighted f) (radial.prod σ) := by
  refine ⟨(measurable_weighted hf).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have h := hasFiniteIntegral_iff_enorm.mp hi.2
  rw [lintegral_weight hf.enorm] at h
  simpa only [weighted, enorm_smul, Real.enorm_of_nonneg (sq_nonneg _), weight] using h

/-- Polar substitution for absolutely integrable Borel functions, with
Borel finite-section sets and zero on the exceptional sets in both orders. -/
theorem polar_complex {f : Space → ℂ} (hf : Measurable f) (hi : Integrable f volume) :
    (∫ x, f x) = (∫ r, ∫ w, weighted f (r, w) ∂σ ∂radial) ∧
    (∫ x, f x) = (∫ w, ∫ r, weighted f (r, w) ∂radial ∂σ) ∧
    BorelSections radial σ (weighted f) ∧ BorelSections σ radial (weighted f ∘ Prod.swap) := by
  have hm := measurable_weighted hf
  have hp := integrable_weighted hf hi
  have he : (∫ x, f x) = ∫ p, weighted f p ∂radial.prod σ := by
    rw [integral_polar_three hi, integral_prod _ hp]
    apply integral_congr_ae
    exact .of_forall fun r => (integral_smul _ _).symm
  exact ⟨he.trans (integral_prod _ hp), he.trans (integral_prod_symm _ hp),
    borelSections hm hp, borelSections (hm.comp measurable_swap) hp.swap⟩

end Curvature.Coarea.Polar
