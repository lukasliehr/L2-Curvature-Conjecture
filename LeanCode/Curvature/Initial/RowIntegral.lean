import Curvature.Initial.RowIntegral.Bulk
import Curvature.Initial.RowRadial.Trace

/-!
# One angular multiplier for a separated row and the separated pairing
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

/-- Each row has its own uniform polynomial bound. The constants
come from the fixed numerical parameters before the pair, spatial
data or frequency are supplied. -/
theorem rows (a : Parameters) : RowsBound a := by
  intro R
  refine ⟨cost a R RowRadial.cost,cost_nonneg ..,?_⟩
  intro P ha f g
  exact integrate f g ha R RowRadial.cost (fun h => bulk f g ha R h)
    (fun h => RowRadial.trace f g R.polynomial ha.tests.hessian h)

/-- The finite list of rows is common to all tested pairs. -/
theorem near (a : Parameters) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ L, 1 ≤ L ∧ NearSupply.Bound a C L :=
  NearSupply.estimate (rows a)

theorem separated (a : Parameters) :
    ∃ C : ℝ, 1 ≤ C ∧ NearSupply.Bound a C (NearSupply.separation a) :=
  NearSupply.assembly (rows a)

end Curvature.Initial.RowIntegral
