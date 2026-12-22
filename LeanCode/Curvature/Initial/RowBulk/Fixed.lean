import Curvature.Initial.RowBulk.Angle
import Curvature.Initial.RowDecomposition.Admissible

/-!
# The two fixed-angle bulk bounds

On the second spectral cap take the conjugate of the entire
wave. Both orientations are therefore estimates of the original
coefficient, with the original polynomial.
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


include hM h

theorem left_fixed (hB : Bulk P C .left .right f g)
    {z : Sphere} (hz : z ∈ (R).cap)
    (hm : ∀ j, Measurable (RowMultiplier.left P Q u v j z)) :
    ‖RowRadial.left P u v (coefficient P Q f g) z‖ ≤
      partialCost P M C * ‖u.val‖ * RowRadial.b R v z := by
  obtain ⟨j,hj,rfl,hg⟩ := hB
  rw [left_identity]
  exact pairing (norm_nonneg _) (RowRadial.b_nonneg _ _ _)
    (hm j) (measurable_slice h.second _)
    (by rw [ofReal_norm]; exact hM.left hj hz) (hg _ hz)

theorem right_fixed (hB : Bulk P C .right .left g f)
    {w : Sphere} (hw : w ∈ (L).cap)
    (hm : ∀ j, Measurable (RowMultiplier.right P Q u v j w)) :
    ‖RowRadial.right P u v (coefficient P Q f g) w‖ ≤
      partialCost P M C * ‖v.val‖ * RowRadial.b L u w := by
  obtain ⟨j,hj,rfl,hf⟩ := hB
  rw [right_identity]
  exact pairing (norm_nonneg _) (RowRadial.b_nonneg _ _ _)
    (hm j) (measurable_slice h.first _)
    (by rw [ofReal_norm]; exact hM.right hj hw) (hf _ hw)

end Curvature.Initial.RowBulk
