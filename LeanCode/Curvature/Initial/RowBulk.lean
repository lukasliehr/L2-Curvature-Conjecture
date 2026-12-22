import Curvature.Initial.RowBulk.Measurable
import Curvature.Initial.RowRadial.Bulk

/-!
# Bulk bounds for a separated row

For `st:fd084-1:integrate-row`, pair the inserted wave with the
remaining spatial field at its own angle. The final angular
integration absorbs a cap radius, leaving the same square-root
gain in either orientation.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowBulk
open Angular (Sphere Space σ)
open StructuredSymbol (Pair)
open RowDecomposition (Term Bulk FieldFn coefficient bulk bulkSize ratio qBound)
open CapIncrements (evaluate)
open Differentiate (normalization unit)
open Parabolic.Graph (Ambient)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Pair} {C M : ℝ} {Q : Rows.Value} {f g : FieldFn}

variable (u : P.pair.left.inputs) (v : P.pair.right.inputs)
    (hM : RowMultiplier.Estimate P Q u v M)
    (hq : Rows.Polynomial Q) (hn : CapTests.NormalHessian P.G P.C₁)
    (h : Term P C f g)
local notation "L" => P.pair.left
local notation "R" => P.pair.right


include hM hq hn h

theorem left (hB : Bulk P C .left .right f g) :
    ‖CompactPair.I P u v (coefficient P Q f g)‖ ≤
      cost M P.caps.c C * P.caps.Λ⁻¹ * P.d⁻¹^2 * (bulkSize P * √(ratio P)) *
      ‖u.val‖ * ‖v.val‖ := by
  rw [RowRadial.left_eq P u v (h.admissible hq hn)]
  exact angle (norm_nonneg u.val) R v fun z hz =>
    left_fixed u v hM h hB hz (fun j => left_measurable P hq u v j z)

theorem right (hB : Bulk P C .right .left g f) :
    ‖CompactPair.I P u v (coefficient P Q f g)‖ ≤
      cost M P.caps.c C * P.caps.Λ⁻¹ * P.d⁻¹^2 * (bulkSize P * √(ratio P)) *
      ‖u.val‖ * ‖v.val‖ := by
  rw [RowRadial.right_eq P u v (h.admissible hq hn),mul_right_comm _ ‖u.val‖ ‖v.val‖]
  exact angle (norm_nonneg v.val) L u fun w hw =>
    right_fixed u v hM h hB hw (fun j => right_measurable P hq u v j w)

end Curvature.Initial.RowBulk
