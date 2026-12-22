import Curvature.Initial.RowIntegral.Uniform
import Curvature.Initial.RowMultiplier
import Curvature.Initial.RowBulk

/-!
# The bulk term with either ordering of the two caps
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowIntegral
open Angular (Sphere Space)
open StructuredSymbol (Pair)
open CapTests (Tests)
open Rows (Row)
open RowDecomposition (row coefficient FieldFn Bulk Trace Term Split ratio bulkSize traceSize qBound)
open CompactPair (Coefficient frequencies kernel I)
open NearSupply (Parameters For factor RowsBound)
open Differentiate (normalization)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {a : Parameters} {P : Pair} {R : Row} {C B J : ℝ} {Q : Rows.Value}
    {f g : FieldFn} (u : P.pair.left.inputs) (v : P.pair.right.inputs)

variable (ha : For a P)
include ha

theorem inserted (R : Row) : RowMultiplier.Estimate P R.q u v (multiplierCost a R) := by
  rw [← multiplier ha]
  exact RowMultiplier.estimate ha.tests R.polynomial u v

theorem bulk (R : Row) (h : Term P (splitCost a) f g)
    (hB : Bulk P (splitCost a) .left .right f g ∨ Bulk P (splitCost a) .right .left g f) :
    ‖I P u v (coefficient P R.q f g)‖ ≤ RowBulk.cost (multiplierCost a R) P.caps.c
      (splitCost a) * P.caps.Λ⁻¹ * P.d⁻¹^2 * (bulkSize P * √(ratio P)) * ‖u.val‖ * ‖v.val‖ := by
  have hm := inserted u v ha R
  rcases hB with hl|hr
  · exact RowBulk.left u v hm R.polynomial ha.tests.hessian h hl
  exact RowBulk.right u v hm R.polynomial ha.tests.hessian h hr

end Curvature.Initial.RowIntegral
