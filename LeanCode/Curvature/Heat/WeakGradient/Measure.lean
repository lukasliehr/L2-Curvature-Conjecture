import Curvature.Heat.Plane.Metric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Comparing area with Lebesgue measure

Lemma 22.11(5) (`st:heat-a:form-domain`). Both measure comparisons
are uniform on the entire chart. The inverse density in a weak test
cancels the density of area exactly.
-/

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Curvature.Heat.Plane.Comparable

variable {c : ℝ} (P : Comparable c)

theorem le_volume : P.μ ≤ ENNReal.ofReal c • (volume : Measure X) := by
  rw [← withDensity_const]
  exact withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (P.density x).2)

theorem volume_le : (volume : Measure X) ≤ ENNReal.ofReal c • P.μ := by
  rw [μ, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine (withDensity_one (μ := (volume : Measure X))).symm.le.trans (withDensity_mono ?_)
  filter_upwards with x
  change 1 ≤ ENNReal.ofReal c * ENNReal.ofReal (P.ρ x)
  rw [← ENNReal.ofReal_mul P.pos.le, ← ENNReal.ofReal_one,mul_comm c]
  exact ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ P.pos).mp (P.density x).1)

theorem memLp_iff {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : X → E} :
    MemLp f p P.μ ↔ MemLp f p volume :=
  ⟨MemLp.of_measure_le_smul ENNReal.ofReal_ne_top P.volume_le,
    MemLp.of_measure_le_smul ENNReal.ofReal_ne_top P.le_volume⟩

theorem integral_inv_density (f : X → ℂ) :
    (∫ x, ((P.ρ x)⁻¹ : ℝ) • f x ∂P.μ) = ∫ x, f x := by
  rw [μ,integral_withDensity_eq_integral_toReal_smul
    P.density_smooth.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (P.density_pos x).le,smul_inv_smul₀ (P.density_pos x).ne']

end Curvature.Heat.Plane.Comparable
