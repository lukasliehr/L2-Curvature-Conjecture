import Curvature.Atoms.WeightedSum
import Curvature.Measure.Dilation

/-!
# Weighted Euclidean dilation

Lemma 36.8 (`st:xb-039:weighted-dilation`). A measurable equivalence
transports the extended norm directly. Neither finiteness of the norm
nor a choice of representative of the array is needed.
-/

open MeasureTheory
open scoped ENNReal

namespace Curvature.Atoms

open Weighted (X)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weighted_dilation {r : ℝ} (hr : 0 < r) (W : X → ℝ) (F : X → E) :
    eLpNorm (fun x => W x • F (r • x)) 2 volume =
      ENNReal.ofReal (r ^ (-3/2 : ℝ)) * eLpNorm (fun x => W (r⁻¹ • x) • F x) 2 volume := by
  let G := fun x => W (r⁻¹ • x) • F x
  have he : (fun x => W x • F (r • x)) = G ∘ dilationEquiv (0 : X) hr := by
    funext x
    change W x • F (r • x) = W (r⁻¹ • (0 + r • x)) • F (0 + r • x)
    rw [zero_add,inv_smul_smul₀ hr.ne']
  have hp := dilation_preserving volume (0 : X) hr
  rw [show Module.finrank ℝ X = 3 from finrank_euclideanSpace_fin] at hp
  rw [he,← (dilationEquiv (0 : X) hr).measurableEmbedding.eLpNorm_map_measure,hp.map_eq,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne',smul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ (r^3)⁻¹ by positivity) ENNReal.toReal_nonneg]
  have h : (r^3)⁻¹ = r ^ (-(3:ℝ)) := by rw [Real.rpow_neg hr.le]; norm_num
  rw [h,← Real.rpow_mul hr.le,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat,
    ← mul_div_assoc,mul_one]

end Curvature.Atoms
