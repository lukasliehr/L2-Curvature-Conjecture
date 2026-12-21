import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Estimate
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Metric
import Curvature.Initial.ForcedStrip.FirstNormal.Gradient.Second
import Curvature.Initial.ForcedStrip.VectorTrace.Continuity.Tensor
import Curvature.Initial.ForcedStrip.LapseMultipliers.Energy

/-!
# Low-order inputs to the first normal estimate

Lemma 49.22 (`st:initial-angular:W-bounds`). Use the full derivative
of the projected gradient in the endomorphism term, and the full
ambient derivative of the second form in the normal row. In these
two bounds, keeping the normal derivative only enlarges the norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame times dV derivativeLength)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH stripLp stripSup mixedComponents)
open Low (vectorSize kArray)
open VectorTrace (normalForm magnitude_continuous)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}

open LapseMultipliers (size_continuous full_continuous)
open VectorTrace (smooth_tensorD_along magnitude_continuous_of_smooth)
open RicciCoordinates (coord)
open Continuity (invRoot)
open Sobolev (axis)

namespace Bulk
variable (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "W" => F.W w g d
local notation "v₁" => F.v w g d
local notation "X₁" => mixedH F w 2 2 v₁

include H

private theorem metric_frame (i : Fin 3) : ContDiff ℝ ∞ (fun x => frame (g x) i) := by
  have hr : ContDiff ℝ ∞ (fun x => invRoot (g x)) := contDiffOn_univ.mp
    (Alignment.MatrixRoots.field_smooth H.ambient.data.metric.contDiffOn
      (fun x _ => H.ambient.data.positive x)).2
  apply (contDiff_piLp 2).mpr
  intro j
  change ContDiff ℝ ∞ (fun x => ∑ l, invRoot (g x) j l * axis i l)
  exact ContDiff.sum fun l _ =>
    ((coord j l).contDiff.comp hr).mul contDiff_const

theorem full_tensor {r t : ℕ} {u : Ambient → AmbientTensor r t}
    (hu : Regular (F.S w) u) :
    ContinuousOn (F.tensorDLength g w u) (F.S w) :=
  (continuousOn_finsetSum _ fun i _ =>
    (magnitude_continuous_of_smooth H
      (smooth_tensorD_along H hu (metric_frame H i).contDiffOn)).pow 2).sqrt

theorem regular_k (w : Sphere) : Regular (F.S w) (kArray k) :=
  (JointRegular.fixed (F := F) (smooth_kArray H)).restrict w

theorem W_continuous : ContinuousOn (vectorSize g W) (F.S w) :=
  size_continuous H (H.inverse.regular_W H.ambient d).smooth.continuousOn

theorem p_continuous (w : Sphere) : ContinuousOn (vectorSize g (F.dP g w (F.a g w))) (F.S w) :=
  size_continuous H ((H.inverse.joint_dP_a H.ambient).restrict w).smooth.continuousOn

theorem theta_continuous (w : Sphere) : ContinuousOn (magnitude g (F.thetaArray g w)) (F.S w) :=
  magnitude_continuous H ((H.inverse.joint_thetaArray H.ambient).restrict w)

theorem p_top (w : Sphere) : mixedLp F g w ⊤ 4 (vectorSize g (F.dP g w (F.a g w))) ≤ Z := by
  have hh := H.low.lapse w
  unfold Low.lapseSize Low.spatialLapse at hh
  exact le_add_self.trans (le_self_add.trans (le_self_add.trans
    (le_self_add.trans (le_self_add.trans (le_self_add.trans hh)))))

theorem theta_top (w : Sphere) : mixedLp F g w ⊤ 4 (magnitude g (F.thetaArray g w)) ≤ Z :=
  le_add_self.trans (le_self_add.trans (H.low.theta w))

theorem theta_derivative (w : Sphere) : Estimate F g w 2 (F.tensorDLength g w (F.thetaArray g w)) Z :=
  ⟨full_tensor H ((H.inverse.joint_thetaArray H.ambient).restrict w),le_add_self.trans
    (H.low.theta w)⟩

theorem k_four (w : Sphere) : Estimate F g w 4 (magnitude g (kArray k)) Z :=
  ⟨magnitude_continuous H (regular_k H w),le_self_add.trans (H.low.second w)⟩

theorem dk_two (w : Sphere) : stripLp F g w 2 (derivativeLength g k) ≤ Z := by
  have hh := H.ambient.size
  unfold Continuity.geometricNorm at hh
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (le_add_self.trans (le_add_self.trans hh))

theorem dN_four (w : Sphere) : Estimate F g w 4 (F.vectorDLength g w (F.N g w)) Z :=
  ⟨full_continuous H ((H.inverse.joint_N H.ambient).restrict w),
    (LapseMultipliers.low H w).2.2.2.2.2⟩

include hsmall

theorem dp_two (w : Sphere) : Estimate F g w 2 (F.vectorDLength g w (F.dP g w (F.a g w))) (29 * Z) :=
  ⟨full_continuous H ((H.inverse.joint_dP_a H.ambient).restrict w),
    le_add_self.trans (LapseMultipliers.energy H w hsmall)⟩

theorem dv_two : Estimate F g w 2 (vectorSize g (F.dP g w v₁))
    (ENNReal.ofReal (gradientCost CL) * X₁) :=
  ⟨gradient_continuous H (H.inverse.regular_v H.ambient d),gradient_mixed_two H hsmall d⟩

end Bulk
end Curvature.Initial.ForcedStrip.FirstNormal
