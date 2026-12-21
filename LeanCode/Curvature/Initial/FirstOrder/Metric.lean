import Curvature.Initial.FirstOrder.Metric.Trace

/-!
# Full metric-gradient estimate on the graph strip

The last assertion of `st:fd067-1:graph-first-order`. One constant
depending only on the data bound gives the sum of both global
norms and the uniform half-order and fourth norms of the slices.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FirstOrder.Metric
open Parabolic.Graph (Field Label)
open RicciCoordinates (grad)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)

variable {C ε b : ℝ} {g : Field} {f dt : Label → ℝ}

private theorem budget (C : ℝ) (hε : 0 ≤ ε) :
    ENNReal.ofReal (globalCost C * ε) + ENNReal.ofReal (globalCost C * ε) +
      (1 + planeCost) * ENNReal.ofReal (traceCost C * ε) = ENNReal.ofReal (metricCost C * ε) := by
  have hp := plane_pos
  have hg := globalCost_nonneg C
  have ht := traceCost_nonneg C
  have he : 1 + planeCost = ENNReal.ofReal (1 + Sharp.PlaneSobolev.C (1/2)) := by
    rw [ENNReal.ofReal_add zero_le_one hp.le,ENNReal.ofReal_one,planeCost]
  rw [he,← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + Sharp.PlaneSobolev.C (1/2)),
    ← ENNReal.ofReal_add (by positivity) (by positivity : 0 ≤ globalCost C * ε),
    ← ENNReal.ofReal_add (by positivity) (by positivity),metricCost]
  congr 1
  ring

theorem estimate (h : GraphMeasures.Data b g f dt) (hcomp : HasCompactSupport (grad g))
    (hC : 1 ≤ C) (hε : 0 ≤ ε) (_hε' : ε ≤ 1)
    (hsize : eLpNorm (partialLength g) 2 volume + eLpNorm (secondPartialLength g) 2 volume ≤
      ENNReal.ofReal (√2 * C * ε)) :
    ∃ z : Path b, Represents g f z ∧
      eLpNorm (partialLength g) 4 volume + eLpNorm (partialLength g) 6 volume +
        traceSize g f z ≤ ENNReal.ofReal (metricCost C * ε) := by
  obtain ⟨z,hz,ht⟩ := trace_path h hC hε hsize
  obtain ⟨h₄,h₆⟩ := global_bounds h hcomp hC hsize
  exact ⟨z,hz,(add_le_add (add_le_add h₄ h₆)
    ((traces_bound hz).trans (mul_le_mul_right ht _))).trans_eq (budget C hε)⟩

end Curvature.Initial.FirstOrder.Metric
