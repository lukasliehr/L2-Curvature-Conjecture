import Curvature.Initial.ForcedStrip.FirstNormal
import Curvature.Initial.ForcedStrip.FirstTheta.Slots
import Curvature.Initial.ForcedStrip.FirstTheta.Bounds

/-!
# The first angular variation of the second form

Lemma 49.23 (`st:initial-angular:first-T`). Combine the varied
Riccati estimate with the graph estimate for the normal, then
apply the incoming-value inequality to the actual tensor.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (mixedH stripLp)
open FirstThresholds (small joint)

def constant (CL : ℝ) := (CL + 1) * 64 * majorantCost CL (FirstNormal.constant CL)

variable {CL ε : ℝ} {τ : Types} {g k : Field} {F : Phase} {w : Sphere}
    (H : Datum τ CL ε g k F) (hε : ε ≤ joint CL) (d : Direction w)

theorem constant_pos (hc : 1 ≤ CL) : 0 < constant CL := by
  have hm := majorantCost_pos hc (FirstNormal.constant_pos hc).le
  have hp := zero_lt_one.trans_le hc
  unfold constant
  positivity

local notation "T" => F.T₁ w g d
local notation "X" => mixedH F w 2 2 (F.v w g d)
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "C" => majorantCost CL (FirstNormal.constant CL)

include H

theorem incoming :
    F.tensorNorm g w 2 T ≤ ENNReal.ofReal CL * F.derivativeNorm g w T :=
  H.calculus.traces.incoming w τ.covariant T (H.inverse.regular_T₁ H.ambient d)
    (H.closure_finite d).2.1 (fun _ hx => (H.incoming_zero d hx).2.2.2.1)

include hε

theorem derivative :
    F.derivativeNorm g w T ≤ 64 * (ENNReal.ofReal C * (X + ENNReal.ofReal ε * B)) := by
  have hs := small H.ambient.constant (le_min_iff.mp hε).1
  have hm := majorant_bound H hs d (FirstNormal.constant_pos H.ambient.constant).le
    (FirstNormal.tangent_bound H hε d)
  rw [show (64:ℝ≥0∞) = ENNReal.ofReal 64 by norm_num]
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2) (mul_le_mul_right hm _)
  filter_upwards [ae_restrict_mem (μ := Continuity.dV g) (Volume.closed w F).measurableSet]
    with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ F.tensorDLength g w T x from Real.sqrt_nonneg _)]
  exact (derivative_le H hs d hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

theorem estimate :
    F.firstThetaSize w g d ≤ ENNReal.ofReal (constant CL) * X +
      ENNReal.ofReal (constant CL) * ENNReal.ofReal ε * B := by
  have hc := zero_lt_one.trans_le H.ambient.constant
  have hd := derivative H hε d
  refine (add_le_add ((incoming H d).trans (mul_le_mul_right hd _)) hd).trans_eq ?_
  rw [constant,ENNReal.ofReal_mul (by positivity : 0 ≤ (CL + 1) * 64),
    ENNReal.ofReal_mul (by positivity : 0 ≤ CL + 1),ENNReal.ofReal_add hc.le zero_le_one]
  norm_num
  ring

end Curvature.Initial.ForcedStrip.FirstTheta
