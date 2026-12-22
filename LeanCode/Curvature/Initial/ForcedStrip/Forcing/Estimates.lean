import Curvature.Initial.ForcedStrip.Forcing.Estimates.Embedding
import Curvature.Initial.ForcedStrip.Forcing.Estimates.Products

/-!
# Strong products in the mixed negative norm

For `st:initial-angular:r-forcing`, the first spatial norm is
handled by (P3)(i). The second spatial norm needs only the
area comparison and contractive lowering of the Sobolev order.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH)
open FirstNormal.Bulk (Estimate)
open VectorTrace.Bulk (pull_measurable)

set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace MixedEstimate

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {p A B : ℝ≥0∞} {u v : Ambient → ℝ}

include H

theorem negative_two (hsmall : CL*ε ≤ 1/2) (hu : MixedEstimate F g w 2 u A) :
    mixedH F w 2 (-3/2) u ≤ 2 * A := by
  have hm : AEMeasurable (fun s => leafH F w s 0 u) timeMeasure :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (Measurable.scalar hu.continuous 0).measurable
  have hc : Norms.factor CL ε ≤ 2 := by
    have hg := LapseMultipliers.vector_cost H hsmall
    have he : Norms.cost 1 0 = 6 := by
      norm_num [Norms.cost,Norms.count,Fintype.card_congr LapseMultipliers.vectorIndex]
    rw [Norms.upperCost,he,ENNReal.ofReal_ofNat] at hg
    exact (ENNReal.mul_le_mul_iff_right (by norm_num : (6:ℝ≥0∞) ≠ 0) (by norm_num)).mp
      (hg.trans_eq (by norm_num))
  refine (zero_lower hu.continuous).trans (le_trans
    (Norms.time_le 2 (Norms.factor CL ε) hm (measurable H hu.continuous 2) ?_)
    (mul_le_mul' hc hu.bound))
  intro s hs
  exact (Norms.scalar H.ambient hs (H.low.slope_bound w s hs)
    (hu.continuous.comp_continuous (F.chart w hs).1.continuous
      (fun _ => F.mem w ⟨hs,trivial⟩))).1

end MixedEstimate
end Curvature.Initial.ForcedStrip.Forcing
