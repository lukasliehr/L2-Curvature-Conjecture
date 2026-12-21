import Curvature.Initial.ForcedStrip.VectorTrace.Mixed.Bounds
import Curvature.Initial.ForcedStrip.VectorTrace.Continuity.Magnitude

/-!
# Graph bounds in the mixed fourth norm

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). The
weighted estimate for the endomorphism and two-tensor is used by
the bulk products. The graph estimate also controls the covariant
tangential gradient and the full Cartesian supremum.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label)
open RicciCoordinates (form field)
open Continuity (frame times box length)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH)
open Low (symbolLength vectorSize)
open Sobolev (sum_coord_axis axis)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    {c x : Ambient} {s : ℝ}

variable (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (h : Fields F g w V T B c ε)
include H hsmall h

theorem mixed_bound :
    ENNReal.ofReal ε * (mixedLp F g w 2 4 (magnitude g T) + mixedLp F g w 2 4 (magnitude g B)) ≤
      ENNReal.ofReal (mixedCost CL) * D F g w V T B c ε :=
  Mixed.bound_of_continuous H hsmall h (magnitude_continuous H h.tensor)
    (magnitude_continuous H (regular_normalForm H h.tensor)) (magnitude_continuous H h.operator)

theorem mixed_graph_bound :
    ENNReal.ofReal ε * (mixedLp F g w 2 4 (F.vectorPLength g w V) +
      mixedLp F g w 2 4 (magnitude g T) + Norms.stripSup F w (fun x => ‖V x‖)) ≤
      ENNReal.ofReal (mixedDerivativeCost CL + mixedCost CL + 3 * cost CL) * D F g w V T B c ε := by
  have hc := zero_lt_one.trans_le H.ambient.constant
  have hd := mixedDerivativeCost_nonneg H.ambient.constant
  have hm := zero_le_one.trans (mixedCost_one H.ambient.constant)
  have hk : 0 ≤ cost CL := by unfold cost; positivity
  rw [mul_add,mul_add,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hd hm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
    ENNReal.ofReal_ofNat,add_mul,add_mul]
  exact add_le_add (add_le_add (Mixed.weighted_derivative H hsmall h)
    ((mul_le_mul_right le_self_add _).trans (mixed_bound H hsmall h))) (Mixed.weighted_sup H h)

end Curvature.Initial.ForcedStrip.VectorTrace
