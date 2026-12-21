import Curvature.Bel.Cuts.ChartLimit.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Rescaling the level coordinate

For `st:fd021-1:face-limits`, the level chart is followed by a
dilation of the first factor alone. Its positive scale gives the exact
factor cancelling the reciprocal width of the derivative strip.
-/

open Filter MeasureTheory Set

noncomputable section

namespace Curvature.Bel.Cuts.ChartLimit

variable {ι : Type*} (S : Set ι) (i : ι) (m : ℕ)

theorem map_stretch :
    (volume : Measure ChartPoint).map (stretch S i m) =
      ENNReal.ofReal (width S i m)⁻¹ • (volume : Measure ChartPoint) := by
  change Measure.map (Prod.map (fun x : ℝ => width S i m • x) (id : ChartSpace → ChartSpace))
    ((volume : Measure ℝ).prod volume) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id,Measure.map_id,
    Measure.map_addHaar_smul volume (width_pos S i m).ne',
    Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr (width_pos S i m)),
    Measure.prod_smul_left]
  rfl

theorem integrable_stretch (f : ChartPoint → ℝ) (hf : Integrable f) :
    Integrable (fun p => f (stretch S i m p)) volume := by
  have hm : Integrable f (volume.map (stretch S i m)) := by
    rw [map_stretch]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_measurable (continuous_stretch S i m).measurable

theorem integral_dilate (f : ChartPoint → ℝ) (hf : Integrable f) :
    (∫ p, f p) = ∫ p, width S i m * f (stretch S i m p) := by
  have hm : Integrable f (volume.map (stretch S i m)) := by
    rw [map_stretch]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  rw [integral_const_mul,← integral_map (continuous_stretch S i m).measurable.aemeasurable hm.1,
    map_stretch,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr (width_pos S i m)).le,
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (width_pos S i m).ne',one_mul]

end Curvature.Bel.Cuts.ChartLimit
