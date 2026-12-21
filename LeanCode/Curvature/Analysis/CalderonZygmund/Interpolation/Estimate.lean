import Curvature.Analysis.CalderonZygmund.Interpolation.Threshold

/-!
# Interpolation above two with explicit constants

Lemma 11.19 (`st:cz-a:interpolation`). Integrate the superlevel
inequality for every L² input. All estimates are in extended norms,
so no prior finiteness of the output norm is required.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Elliptic.CZ
namespace Interpolation

variable {p r A : ℝ} {T : L2 →L[ℂ] L2}

theorem constant_power (hp : 2 < p) (hr : p < r) (ha : 0 ≤ A) (u : ℝ≥0∞) :
    ENNReal.ofReal p * (4 * (u ^ p / ENNReal.ofReal (p-2)) +
      ENNReal.ofReal ((2*A)^r) * (u ^ p / ENNReal.ofReal (r-p))) =
      (ENNReal.ofReal (interpolationConstant p r A) * u) ^ p := by
  have hp₀ : 0 < p := by linarith
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr hr
  have h₃ : 0 ≤ 4 * p / (p - 2) + p * (2 * A) ^ r / (r - p) := by positivity
  rw [interpolationConstant,ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
    ← ENNReal.ofReal_rpow_of_nonneg h₃ (by positivity),one_div,ENNReal.rpow_inv_rpow hp₀.ne',
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos h₁,ENNReal.ofReal_div_of_pos h₂,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_mul hp₀.le]
  norm_num only [ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv]
  ring

theorem interpolate (h₂ : Estimate T 2 1) (hT : Estimate T r A) (hp : 2 < p)
    (hr : p < r) (ha : 0 ≤ A) : Estimate T p (interpolationConstant p r A) := by
  intro f
  have hp₀ : 0 < p := by linarith
  have hr₀ := hp₀.trans hr
  have hf := (Lp.stronglyMeasurable f).measurable
  have hs := above_measurable hf
  have hhi := layer_integral hp₀ hf hs (sub_pos.mpr hp) (split_above hp (by norm_num) f)
  have hlo := layer_integral hp₀ hf hs.compl (sub_pos.mpr hr) (split_below hr hp₀ f)
  rw [← ENNReal.rpow_le_rpow_iff hp₀,norm_power hp₀,
    layer_cake (Lp.memLp (T f)).1.aemeasurable hp₀,← constant_power hp hr ha]
  refine mul_le_mul_right (le_trans (lintegral_mono_ae (g := fun t =>
    4 * layer p 2 f (above f) t + ENNReal.ofReal ((2*A)^r) * layer p r f (above f)ᶜ t) ?_) ?_) _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using threshold h₂ hT hr₀ ha f ht p
  · have hm : Measurable (fun t => 4 * layer p 2 f (above f) t) := measurable_const.mul (layer_measurable hf hs)
    rw [lintegral_add_left hm,
      lintegral_const_mul _ (layer_measurable hf hs),
      lintegral_const_mul _ (layer_measurable hf hs.compl),hhi,hlo]

end Interpolation
end Curvature.Elliptic.CZ
