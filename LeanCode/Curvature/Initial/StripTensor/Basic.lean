import Curvature.Initial.FirstOrder.Tensor.Basic
import Curvature.Initial.ForcedStrip.Calculus
import Curvature.Initial.TrialPrefix

/-!
# Components of a strip tensor in a rotated frame

The first-order tensor estimate uses a singleton family. In
`Tensor.act` the upper slots are multiplied on the left by the
inverse matrix, and the lower slots on the right by the matrix.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripTensor
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region)
open Local (rotate)
open ForcedStrip (Phase Regular AmbientTensor entries)
open RicciCoordinates (Mat form field)
open FirstOrder.Tensor (TField Smooth entry gamma ordinary)
open Curvature.Tensor (Entries covar)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

def rotateField {r t : ℕ} (Q : Mat 3) (T : Ambient → AmbientTensor r t) : TField 1 r t :=
  fun _ x => Tensor.act Qᵀ Q (entries (T (euclideanOperator Q x)))

theorem rotateField_apply {r t : ℕ} (Q : Mat 3) (T : Ambient → AmbientTensor r t)
    (x : Ambient) (i : Fin 1) :
    rotateField Q T i x = Tensor.act Qᵀ Q (entries (T (euclideanOperator Q x))) := rfl

end Curvature.Initial.StripTensor
