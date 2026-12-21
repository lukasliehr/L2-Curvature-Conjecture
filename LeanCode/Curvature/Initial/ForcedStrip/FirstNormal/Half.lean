import Curvature.Initial.ForcedStrip.FirstNormal.Half.Integrated
import Curvature.Initial.ForcedStrip.FirstNormal.Derivative

/-!
# Normal regularity of the first angular variation

Part 2 of Lemma 49.22 (`st:initial-angular:W-bounds`).
The estimate holds under the first threshold, before using the graph
estimate for the second tangential derivatives.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (mixedComponents mixedH)
open Phase (coordinate)

def halfCost (CL : ℝ) : ℝ :=
  (Half.totalCost (ENNReal.ofReal CL) (ENNReal.ofReal (LapseMultipliers.constant CL))
    (ENNReal.ofReal (multiplierCost CL))).toReal

theorem halfCost_finite (CL : ℝ) :
    Half.totalCost (ENNReal.ofReal CL) (ENNReal.ofReal (LapseMultipliers.constant CL))
      (ENNReal.ofReal (multiplierCost CL)) < ⊤ := by
  unfold Half.totalCost Half.traceCost
  finiteness

theorem halfCost_pos {CL : ℝ} (hCL : 1 ≤ CL) : 0 < halfCost CL := by
  refine ENNReal.toReal_pos ?_ (halfCost_finite CL).ne
  exact ne_of_gt ((ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (Half.reciprocal_pos hCL),
    ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hCL)⟩).trans_le le_self_add)

theorem halfCost_nonneg {CL : ℝ} (hCL : 1 ≤ CL) : 0 ≤ halfCost CL := (halfCost_pos hCL).le

theorem normal_half {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum T CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w) :
    mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w (F.W w g d))) ≤
      ENNReal.ofReal (halfCost CL) * (mixedH F w 2 2 (F.v w g d) +
        ENNReal.ofReal ε * (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)) := by
  rw [halfCost,ENNReal.ofReal_toReal (halfCost_finite CL).ne]
  exact Half.integrated H hsmall d ENNReal.ofReal_lt_top (multiplier_le H hsmall d)

end Curvature.Initial.ForcedStrip.FirstNormal
