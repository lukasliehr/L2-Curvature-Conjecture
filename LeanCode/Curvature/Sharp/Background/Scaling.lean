import Curvature.Sharp.Setting.Basic
import Curvature.Measure.Dilation

/-!
# Changes of variables on the plane

Item (B6) of Remark 23.3. The extended norm identity includes
the case p = ∞, where the inverse real exponent is zero.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

variable {R : ℝ} (hR : 0 < R)

include hR

theorem affine_map (b : X) :
    (volume : Measure X).map (fun x => R • x + b) = ENNReal.ofReal ((R^2)⁻¹) • volume := by
  rw [show (fun x : X => R • x + b) = ⇑(dilationEquiv b hR) from funext fun _ => add_comm _ _,
    (dilation_preserving volume b hR).map_eq]
  rw [show Module.finrank ℝ X = 2 from finrank_euclideanSpace_fin]

theorem affine_null (b : X) {s : Set X} (hs : volume s = 0) :
    volume ((fun x => R • x + b) '' s) = 0 ∧ volume ((fun x => R • x + b) ⁻¹' s) = 0 := by
  simpa only [dilationEquiv,add_comm] using! scaled_null (dilation_preserving volume b hR)
    (inv_pos.mpr (pow_pos hR _)) hs

theorem dilation (b : X) {E : Type*} [NormedAddCommGroup E] (f : X → E) (p : ℝ≥0∞) :
    eLpNorm (fun x => f (R • x + b)) p volume =
      ENNReal.ofReal (R ^ (-2/p.toReal)) * eLpNorm f p volume := by
  have hm : MeasurableEmbedding (fun x => R • x + b) := by
    simpa only [dilationEquiv,add_comm] using! (dilationEquiv b hR).measurableEmbedding
  change eLpNorm (f ∘ fun x => R • x + b) p volume = _
  rw [← hm.eLpNorm_map_measure,affine_map hR,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne',smul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ (R^2)⁻¹ by positivity) ENNReal.toReal_nonneg]
  have he : (R^2)⁻¹ = R ^ (-(2:ℝ)) := by rw [Real.rpow_neg hR.le,Real.rpow_two]
  rw [he,← Real.rpow_mul hR.le,ENNReal.toReal_div,ENNReal.toReal_one,← mul_div_assoc,mul_one]

omit hR in
theorem reflection {E : Type*} [NormedAddCommGroup E] (f : X → E) (p : ℝ≥0∞) :
    eLpNorm (fun x => f (-x)) p volume = eLpNorm f p volume := by
  have hm : MeasurableEmbedding (Neg.neg : X → X) := (Homeomorph.neg X).measurableEmbedding
  change eLpNorm (f ∘ Neg.neg) p volume = _
  rw [← hm.eLpNorm_map_measure,(Measure.measurePreserving_neg (volume : Measure X)).map_eq]

end Curvature.Sharp
