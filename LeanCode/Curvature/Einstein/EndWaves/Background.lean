import Curvature.Einstein.Interval
import Curvature.Einstein.IntegralNorms
import Curvature.Einstein.MultilinearTime
import Curvature.Fourier.Background.Dominated

/-!
# Integration on the smooth Euclidean end

Remark 27.41 (`st:a3-end-wave:background`). The closed subinterval rules
(including zero length and the conversion from oriented integrals),
the one-sided primitive, increments, iterated multilinear rule and
Hölder with both endpoints are those of the cited Einstein lemmas.
The two Bochner orders include integrability of almost all sections.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Curvature.Einstein.EndWaves.Background

export Curvature.Einstein (interval_integral interval_primitive interval_increment
  multilinear_time continuous_product)
export Curvature.Wave (interval_bounds product_integrals increasing_integral)

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {ν : Measure Y}

/-- Only the inner factor is required to be s-finite in the first order. -/
theorem tonelli [SFinite ν] {F : X × Y → ℝ≥0∞} (hF : AEMeasurable F (μ.prod ν)) :
    (∫⁻ z, F z ∂μ.prod ν) = (∫⁻ x, ∫⁻ y, F (x,y) ∂ν ∂μ) ∧
    (SFinite μ → (∫⁻ z, F z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, F (x,y) ∂μ ∂ν) :=
  ⟨lintegral_prod F hF, fun _ => lintegral_prod_symm F hF⟩

/-- Exceptional sets may depend on the sequence index. -/
theorem dominated {u : ℕ → X → E} {f : X → E} {g : X → ℝ}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hg : Integrable g μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ g x) :
    (∀ n, Integrable (u n) μ) ∧ Integrable f μ ∧
    Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨hi,hf,_⟩ := Fourier.dominated_integration hu ht hg hb
  exact ⟨hi,hf,Wave.dominated_integral_seq hg hu hb ht⟩

end Curvature.Einstein.EndWaves.Background
