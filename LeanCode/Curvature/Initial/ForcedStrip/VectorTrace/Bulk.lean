import Curvature.Initial.ForcedStrip.VectorTrace.Bulk.Estimate
import Curvature.Initial.ForcedStrip.VectorTrace.Continuity.Tensor
import Curvature.Initial.ForcedStrip.VectorTrace.Mixed

/-!
# Bulk error estimates for the graph Hessian

In `st:initial-angular:vector-trace-prop`, all estimates use the same
size D. The last product, involving the normal slot of the tensor
derivative, is already included among the errors of the graph columns.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Norms (stripLp magnitude)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2}
    {B : Ambient → AmbientTensor 1 1} {c : Ambient}

def bulkCost (CL : ℝ) := 408 * CL * cost CL + 4 * CL * mixedCost CL + 1

theorem bulkCost_one (hc : 1 ≤ CL) : 1 ≤ bulkCost CL := by
  have hm := zero_lt_one.trans_le (mixedCost_one hc)
  have hl := zero_lt_one.trans_le hc
  unfold bulkCost cost
  exact le_add_of_nonneg_left (by positivity)

include H

theorem theta_continuous (h : Fields F g w V T B c ε) :
    ContinuousOn (fun x => magnitude g (F.thetaArray g w) x * magnitude g T x) (F.S w) :=
  (magnitude_continuous H ((H.inverse.joint_thetaArray H.ambient).restrict w)).mul
    (magnitude_continuous H h.tensor)

theorem error_continuous (h : Fields F g w V T B c ε) :
    ContinuousOn (errorSize F g w V T B) (F.S w) := by
  have hθ := magnitude_continuous H ((H.inverse.joint_thetaArray H.ambient).restrict w)
  have h₁ := (Bulk.source_continuous H hθ).mul h.regular.smooth.continuousOn.norm
  have h₂ := ((Bulk.symbols_continuous H).continuousOn.add hθ).mul
    ((magnitude_continuous H h.tensor).add (magnitude_continuous H h.operator))
  exact (h₁.add h₂).add (tensorP_continuous H h.operator)

theorem error_bulk (hsmall : CL*ε ≤ 1/2) (h : Fields F g w V T B c ε) :
    stripLp F g w 2 (errorSize F g w V T B) ≤
      ENNReal.ofReal (bulkCost CL) * D F g w V T B c ε := by
  have hθ := magnitude_continuous H ((H.inverse.joint_thetaArray H.ambient).restrict w)
  refine (Bulk.estimate H hsmall h hθ (magnitude_continuous H h.tensor)
    (magnitude_continuous H h.operator) (tensorP_continuous H h.operator)).trans ?_
  refine (add_le_add_left (add_le_add_right
    (mul_le_mul_right (mixed_bound H hsmall h) _) _) _).trans_eq ?_
  have hc := zero_lt_one.trans_le H.ambient.constant
  have hm := zero_lt_one.trans_le (mixedCost_one H.ambient.constant)
  have hk : 0 ≤ cost CL := by unfold cost; positivity
  rw [bulkCost,ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_one,
    ENNReal.ofReal_mul (show 0 ≤ 4*CL by positivity)]
  ring

theorem theta_bulk (hsmall : CL*ε ≤ 1/2) (h : Fields F g w V T B c ε) :
    stripLp F g w 2 (fun x => magnitude g (F.thetaArray g w) x * magnitude g T x) ≤
      ENNReal.ofReal (bulkCost CL) * D F g w V T B c ε :=
  (Bulk.theta_le F g w V T B).trans (error_bulk H hsmall h)

end Curvature.Initial.ForcedStrip.VectorTrace
