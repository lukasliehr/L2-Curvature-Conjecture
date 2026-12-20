import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Line calculus and product integrals for the ray formulas

Part 5, `st:ce-radial-b:line-calculus`. The finite interval may collapse.
Off the diagonal only interior derivatives and continuous endpoint values
of the derivatives are used.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Curvature.Extension.Radial

theorem line_calculus {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ContinuousOn f' (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hdf : ∀ x ∈ Ioo a b, HasDerivWithinAt f (f' x) (Ioi x) x)
    (hdg : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x) :
    (∫ x in a..b, f' x) = f b - f a ∧
    (∫ x in a..b, f x * g' x) = f b * g b - f a * g a - ∫ x in a..b, f' x * g x := by
  have hi := hf'.intervalIntegrable_of_Icc hab (μ := volume)
  refine ⟨intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hf hdf hi, ?_⟩
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right _ _ _ _ hi
    (hg'.intervalIntegrable_of_Icc hab)
  · rwa [uIcc_of_le hab]
  · rwa [uIcc_of_le hab]
  · rwa [min_eq_left hab, max_eq_right hab]
  · rwa [min_eq_left hab, max_eq_right hab]

variable {A B V : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure A} {ν : Measure B}
    [SFinite μ] [SFinite ν]

omit [NormedSpace ℝ V] [SFinite μ] in
theorem integrable_of_iterated {f : A × B → V} (hf : StronglyMeasurable f)
    (h : (∫⁻ x, ∫⁻ y, ENNReal.ofReal ‖f (x, y)‖ ∂ν ∂μ) < ∞) :
    Integrable f (μ.prod ν) := by
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  rw [lintegral_prod _ hf.norm.measurable.ennreal_ofReal.aemeasurable]
  exact h

theorem product_integrals {f : A × B → V} (hf : Integrable f (μ.prod ν)) :
    (∫ z, f z ∂μ.prod ν) = (∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
    (∫ z, f z ∂μ.prod ν) = (∫ y, ∫ x, f (x, y) ∂μ ∂ν) :=
  ⟨integral_prod _ hf, (integral_prod _ hf).trans
    (integral_integral_swap (f := fun x y => f (x, y)) hf)⟩

theorem measurable_sections {f : A × B → V} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun x => ∫ y, f (x, y) ∂ν) :=
  hf.integral_prod_right'

theorem integral_to_infinity {a : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi a)) :
    Tendsto (fun b => ∫ x in a..b, f x) atTop (𝓝 (∫ x in Ioi a, f x)) :=
  intervalIntegral_tendsto_integral_Ioi a hf tendsto_id

end Curvature.Extension.Radial
