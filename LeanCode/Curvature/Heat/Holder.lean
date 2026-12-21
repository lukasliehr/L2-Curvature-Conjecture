import Curvature.Measure.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Integrated products of lengths

Part 5, `st:xb-024:holder`. Both endpoint cases are included by the
reciprocal identity in the extended nonnegative reals.
-/

open MeasureTheory
open scoped ENNReal

namespace Curvature.Heat

theorem holder {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : X → E} {g : X → F}
    {p q : ℝ≥0∞} (hpq : p⁻¹ + q⁻¹ = 1) (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) μ ∧
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ lpNorm f p μ * lpNorm g q μ := by
  obtain ⟨hm, _, hb⟩ := holder_norm_mul_norm (r := 1) (by rwa [inv_one]) hf hg
  refine ⟨memLp_one_iff_integrable.mp hm, ?_⟩
  simpa only [Lp.norm_toLp, toReal_eLpNorm hf.1, toReal_eLpNorm hg.1, toReal_eLpNorm hm.1,
    lpNorm_one_eq_integral_norm hm.1, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    using hb

end Curvature.Heat
