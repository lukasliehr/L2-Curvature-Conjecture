import Curvature.Initial.StripTensor.Ordinary
import Curvature.Initial.StripTensor.Connection

/-!
# Rotating a tensor through the strip graph

For `st:initial-angular:forced-strip:inputs`, the covariant
derivative in each direction and the ordinary matrix of its
components agree with the first-order estimate in rotated axes.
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

variable {C ε d : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {r t : ℕ} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    {T : Ambient → AmbientTensor r t}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d)
    (he : EqOn (F.f w) u.solution.f (box 2)) (hT : Regular (F.S w) T)
local notation "Q" => F.Q w
local notation "U" => euclideanOperator (F.Q w)
local notation "f'" => u.solution.f
local notation "g'" => rotate (F.Q w) g

include H he hT

theorem cov {x : Ambient} (hx : x ∈ region 2 f') (v : Ambient) :
    FirstOrder.Tensor.cov 2 g' f' (rotateField Q T) x v 0 =
      Tensor.act Qᵀ Q (entries (F.tensorD g w T (U x) (U v))) := by
  rw [FirstOrder.Tensor.cov,rotateField_apply,ordinary_eq H he hT hx v,
    Phase.tensorD,ForcedStrip.entries_array,frame_eq]
  exact covar_rotate (F.orthogonal w)
    (gamma_intertwine (F.orthogonal w) H.prepared.metric H.prepared.positive x v) _ _

end Curvature.Initial.StripTensor
