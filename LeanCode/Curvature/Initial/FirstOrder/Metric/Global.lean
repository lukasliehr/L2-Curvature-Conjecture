import Curvature.Initial.FirstOrder.Metric.Array
import Curvature.Initial.GraphMeasures.Basic
import Curvature.Sharp.SobolevFour
import Curvature.Sharp.Sobolev.Real

/-!
# Global fourth and sixth norms of the metric derivative

Lemma `st:fd067-1:graph-first-order`. The homogeneous three-dimensional
Sobolev inequality bounds the sixth norm. Interpolation with the
second norm gives the fourth, including the case of zero size.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FirstOrder.Metric
open Parabolic.Graph (Field Ambient Label)
open RicciCoordinates (grad)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open Sobolev (S₃ S₃_pos)

def globalCost (C : ℝ) := (1 + S₃) * √2 * |C|

def traceCost (C : ℝ) := 1152 * √2 * |C|

def metricCost (C : ℝ) := 2 * globalCost C + (1 + Sharp.PlaneSobolev.C (1/2)) * traceCost C

theorem globalCost_nonneg (C : ℝ) : 0 ≤ globalCost C := by
  have := S₃_pos
  unfold globalCost
  positivity

theorem traceCost_nonneg (C : ℝ) : 0 ≤ traceCost C := by unfold traceCost; positivity

theorem plane_pos : 0 < Sharp.PlaneSobolev.C (1/2) :=
  Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range

theorem cost_le (C : ℝ) : globalCost C ≤ metricCost C := by
  have := plane_pos
  unfold metricCost
  exact (le_mul_of_one_le_left (globalCost_nonneg C) (by norm_num : (1:ℝ) ≤ 2)).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (traceCost_nonneg _)))

theorem metricCost_nonneg (C : ℝ) : 0 ≤ metricCost C := (globalCost_nonneg C).trans (cost_le C)

variable {C ε b : ℝ} {g : Field} {f dt : Label → ℝ}
    (h : GraphMeasures.Data b g f dt) (hcomp : HasCompactSupport (grad g))
    (hC : 1 ≤ C) (hε : 0 ≤ ε)
    (hsize : eLpNorm (partialLength g) 2 volume + eLpNorm (secondPartialLength g) 2 volume ≤
      ENNReal.ofReal (√2 * C * ε))

include h hcomp hC hsize in
theorem global_bounds :
    eLpNorm (partialLength g) 4 volume ≤ ENNReal.ofReal (globalCost C * ε) ∧
    eLpNorm (partialLength g) 6 volume ≤ ENNReal.ofReal (globalCost C * ε) := by
  have hC' := zero_le_one.trans hC
  have hc : ENNReal.ofReal (globalCost C * ε) =
      (1 + ENNReal.ofReal S₃) * ENNReal.ofReal (√2 * C * ε) := by
    rw [globalCost,abs_of_nonneg hC',mul_assoc (1+S₃),mul_assoc (1+S₃),
      ENNReal.ofReal_mul (add_nonneg zero_le_one S₃_pos.le),
      ENNReal.ofReal_add zero_le_one S₃_pos.le,ENNReal.ofReal_one]
  rw [hc,← G_norms g 4,← G_norms g 6]
  have h₂ : eLpNorm (G g) 2 volume ≤ ENNReal.ofReal (√2 * C * ε) :=
    (G_norms _ _).trans_le (le_self_add.trans hsize)
  have h₆ := Sobolev.sobolev_three_smooth ((G_smooth h.metric).of_le (by simp)) (G_compact hcomp)
  rw [gradient_norms h.metric] at h₆
  have hs := h₆.trans (mul_le_mul_right (le_add_self.trans hsize) _)
  have hu := hs.trans (mul_le_mul_left (show ENNReal.ofReal S₃ ≤ 1 + ENNReal.ofReal S₃ from le_add_self) _)
  refine ⟨?_,hu⟩
  apply (ENNReal.pow_le_pow_left_iff (by decide : (4:ℕ) ≠ 0)).mp
  have hl := h₂.trans (le_mul_of_one_le_left zero_le (show (1:ℝ≥0∞) ≤ 1 + ENNReal.ofReal S₃ from le_self_add))
  refine (Sharp.SobolevFour.interpolate (G_smooth h.metric).continuous.aestronglyMeasurable).trans
    ((mul_le_mul' hl (ENNReal.pow_le_pow_left hu)).trans_eq ?_)
  exact (pow_succ' _ 3).symm

include h hcomp hC hε in
theorem four (_hε' : ε ≤ 1)
    (hsize : eLpNorm (partialLength g) 2 volume + eLpNorm (secondPartialLength g) 2 volume ≤
      ENNReal.ofReal (√2 * C * ε)) : eLpNorm (partialLength g) 4 volume ≤ ENNReal.ofReal (metricCost C * ε) :=
  (global_bounds h hcomp hC hsize).1.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (cost_le C) hε))

end Curvature.Initial.FirstOrder.Metric
