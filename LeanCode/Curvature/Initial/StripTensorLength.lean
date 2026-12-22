import Curvature.Initial.StripTensorLength.Frame
import Curvature.Initial.StripTensor

/-!
# The rotated first derivative of a tensor on the closed strip

Apply the mixed tensor identity to each direction of differentiation,
then take the full frame sum. All orthogonal changes of axes give the
same norms, including at the two boundary leaves.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripTensorLength
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open RicciCoordinates (Mat)
open Local (rotate)
open Continuity (times box region frame)
open ForcedStrip
open Curvature.Tensor (Entries act_apply act_comp)
open FirstOrder.Tensor (pair pair_square power_transpose)
open Continuity.GeometricRotation (positive sum_frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {r t : ℕ} {G Q : Mat 3}

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d)
open StripTensor (rotateField)

include H

theorem derivSize (he : EqOn (F.f w) u.solution.f (box 2))
    {T : Ambient → AmbientTensor r t} (hT : Regular (F.S w) T) {x : Ambient}
    (hx : x ∈ region 2 u.solution.f) :
    FirstOrder.Tensor.derivSize 2 (rotate (F.Q w) g) u.solution.f (rotateField (F.Q w) T) x =
      F.tensorDLength g w T (euclideanOperator (F.Q w) x) := by
  let y := euclideanOperator (F.Q w) x
  have hp := H.prepared.positive y
  unfold FirstOrder.Tensor.derivSize Phase.tensorDLength
  refine congrArg Real.sqrt (Eq.trans ?_ (direction (F.orthogonal w) hp F g w T y))
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun z : ℝ => z^2)
      (length (F.orthogonal w) hp _ _ (StripTensor.cov H he hT hx _))

end Curvature.Initial.StripTensorLength
