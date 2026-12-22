import Curvature.Initial.StripTensorLength.Algebra
import Curvature.Initial.StripTensor.Basic
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Derivative

/-!
# Rotation of the direction of covariant differentiation

Sum the squared components of the frame derivative over its directional
slot by orthogonal invariance of real linear functionals.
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

open VectorTrace.Elliptic (toFrame tensorLinear)

theorem direction (hQ : Qᵀ * Q = 1) (hG : G.PosDef)
    (F : Phase) (g : Field) (w : Sphere) (T : Ambient → AmbientTensor r t) (x : Ambient) :
    (∑ i, Norms.length G
      (F.tensorD g w T x (euclideanOperator Q (frame (Qᵀ * G * Q) i))) ^ 2) =
    ∑ i, Norms.length G (F.tensorD g w T x (frame G i)) ^ 2 := by
  let L : Ambient →L[ℝ] AmbientTensor r t :=
    ((toFrame G).comp (tensorLinear F g w T x)).toContinuousLinearMap
  change (∑ i, ‖L (euclideanOperator Q (frame (Qᵀ * G * Q) i))‖^2) = ∑ i, ‖L (frame G i)‖^2
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i I => (L (frame G i) I)^2)]
  exact Finset.sum_congr rfl fun I _ =>
    sum_frame hQ hG ((EuclideanSpace.proj I).comp L)

include H

theorem size (T : Ambient → AmbientTensor r t) (x : Ambient) :
    FirstOrder.Tensor.size (rotate (F.Q w) g) (rotateField (F.Q w) T) x =
      Phase.tensorLength g T (euclideanOperator (F.Q w) x) :=
  length (F.orthogonal w) (H.prepared.positive _) _ _ rfl

end Curvature.Initial.StripTensorLength
