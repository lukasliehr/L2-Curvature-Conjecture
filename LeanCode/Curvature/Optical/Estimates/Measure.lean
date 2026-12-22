import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.EssSup

/-!
# Null sets and extended bounds on a plane

Remark 71.3 (`st:fe095-1:measure`). The exceptional set can be chosen
measurable before completion. No measurability is required for the
essential supremum criterion.
-/

open MeasureTheory
open scoped ENNReal

namespace Curvature.Optical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem completion_null_cover {s : Set X} (hs : μ.completion s = 0) :
    ∃ t, s ⊆ t ∧ MeasurableSet t ∧ μ t = 0 :=
  exists_measurable_superset_of_null ((μ.completion_apply s).symm.trans hs)

theorem ae_finite_of_lintegral_lt_top {h : X → ℝ≥0∞} (hm : Measurable h)
    (hi : ∫⁻ x, h x ∂μ < ⊤) : ∀ᵐ x ∂μ, h x < ⊤ :=
  ae_lt_top hm hi.ne

theorem essSup_le_iff (h : X → ℝ≥0∞) (a : ℝ≥0∞) :
    essSup h μ ≤ a ↔ ∀ᵐ x ∂μ, h x ≤ a :=
  ⟨fun he => (ENNReal.ae_le_essSup h).mono fun _ hx => hx.trans he,
    fun ha => essSup_le_of_ae_le a ha⟩

end Curvature.Optical
