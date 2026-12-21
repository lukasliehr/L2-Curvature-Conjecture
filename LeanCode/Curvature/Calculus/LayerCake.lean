import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Layer cake for a normed target

Part 3, `st:cz-a:layer-cake`. The real nonnegative formula in mathlib
uses strict superlevel sets and extended integrals. Applying it to
the norm covers real and complex scalar and vector fields.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Curvature

theorem layer_cake {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : X → E} (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) * μ {x | t < ‖f x‖} := by
  have hn : 0 ≤ᵐ[μ] (fun x => ‖f x‖) := Eventually.of_forall fun _ => norm_nonneg _
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul μ hn hf.norm hp
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    ofReal_norm, mul_comm (μ _)] at h
  exact h

end Curvature
