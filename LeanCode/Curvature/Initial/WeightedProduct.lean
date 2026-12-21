import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integrating against a product-coordinate density

Lemma `st:xb-067:weighted-product`. Only the inner measure
is required to be s-finite.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Initial

theorem weighted_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] {f ρ : X × Y → ℝ≥0∞}
    (hf : Measurable f) (hρ : Measurable ρ) :
    (∫⁻ z, f z ∂(μ.prod ν).withDensity ρ) =
      ∫⁻ x, ∫⁻ y, f (x,y) * ρ (x,y) ∂ν ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ hf,
    lintegral_prod _ (hρ.mul hf).aemeasurable]
  simp only [Pi.mul_apply,mul_comm]

end Curvature.Initial
