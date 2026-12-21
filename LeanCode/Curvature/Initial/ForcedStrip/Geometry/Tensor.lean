import Curvature.Initial.ForcedStrip.Geometry.Basic
import Curvature.Initial.ForcedStrip.Norms.Tensor
import Curvature.Tensor.Derivative.Charts

/-!
# Ambient tensor derivatives along the leaves

Definition 49.5(S3), `st:initial-angular:setting`. Use the same
Cartesian slot action as the chart covariant derivative. A second
leaf derivative subtracts the derivative along the intrinsic
connection of the two tangent fields. Projected Cartesian vectors
supply tangent extensions for the two pointwise slots.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (field)
open Continuity (frame)

variable {r t : ℕ}

def entries (T : AmbientTensor r t) : Tensor.Entries (Fin 3) r t :=
  Matrix.of fun I J => T (I,J)

def array (T : Tensor.Entries (Fin 3) r t) : AmbientTensor r t :=
  WithLp.toLp 2 fun I => T I.1 I.2

@[simp] theorem entries_array (T : Tensor.Entries (Fin 3) r t) : entries (array T) = T := rfl
@[simp] theorem array_entries (T : AmbientTensor r t) : array (entries T) = T := rfl

namespace Phase
variable (F : Phase) (g : Field) (w : Sphere)

def tensorD (T : Ambient → AmbientTensor r t) (x v : Ambient) : AmbientTensor r t :=
  array (Tensor.covar (Tensor.frameMatrix (RicciCoordinates.basis 3)
    (Chart.christoffel (field g) x v)) (entries (T x))
      (entries (fderivWithin ℝ T (F.S w) x v)))

def tensorDP (T : Ambient → AmbientTensor r t) (x v : Ambient) :=
  F.tensorD g w T x (F.projection g w x v)

def tensorN (T : Ambient → AmbientTensor r t) (x : Ambient) :=
  F.tensorD g w T x (F.N g w x)

def tensorLength (T : Ambient → AmbientTensor r t) (x : Ambient) :=
  Norms.length (g x) (T x)

def tensorDLength (T : Ambient → AmbientTensor r t) (x : Ambient) :=
  Real.sqrt (∑ i, Norms.length (g x) (F.tensorD g w T x (frame (g x) i))^2)

def tensorPLength (T : Ambient → AmbientTensor r t) (x : Ambient) :=
  Real.sqrt (∑ i, Norms.length (g x) (F.tensorD g w T x (F.leafFrame g w x i))^2)

def tangentD (V : Ambient → Ambient) (x u : Ambient) :=
  let s := F.u (x,w)
  let y := F.foot w x
  let U := F.foot w (F.projection g w x u)
  let W := fun z => F.foot w (V (F.X w (s,z)))
  F.push w s y (F.D g w s (fun _ => U) W y)

def tensorPPAlong (T : Ambient → AmbientTensor r t) (V : Ambient → Ambient) (x u : Ambient) :=
  F.tensorD g w (fun z => F.tensorD g w T z (V z)) x (F.projection g w x u) -
    F.tensorD g w T x (F.tangentD g w V x u)

def tensorPP (T : Ambient → AmbientTensor r t) (x u v : Ambient) :=
  F.tensorPPAlong g w T (fun z => F.projection g w z v) x u

def tensorPPLength (T : Ambient → AmbientTensor r t) (x : Ambient) :=
  Real.sqrt (∑ i, ∑ j, Norms.length (g x)
    (F.tensorPP g w T x (F.leafFrame g w x i) (F.leafFrame g w x j))^2)

def vectorDD (V : Ambient → Ambient) (x u v : Ambient) :=
  F.vectorD g w (fun z => F.vectorD g w V z v) x u -
    F.vectorD g w V x (Chart.christoffel (field g) x u v)

def vectorPP (V : Ambient → Ambient) (x u v : Ambient) :=
  F.vectorD g w (fun z => F.vectorDP g w V z v) x (F.projection g w x u) -
    F.vectorD g w V x (F.tangentD g w (fun z => F.projection g w z v) x u)

def vectorDLength (V : Ambient → Ambient) (x : Ambient) :=
  Real.sqrt (∑ i, Continuity.length (g x) (F.vectorD g w V x (frame (g x) i))^2)

def vectorPLength (V : Ambient → Ambient) (x : Ambient) :=
  Real.sqrt (∑ i, Continuity.length (g x) (F.vectorD g w V x (F.leafFrame g w x i))^2)

def vectorDDLength (V : Ambient → Ambient) (x : Ambient) :=
  Real.sqrt (∑ i, ∑ j, Continuity.length (g x)
    (F.vectorDD g w V x (frame (g x) i) (frame (g x) j))^2)

def vectorPPLength (V : Ambient → Ambient) (x : Ambient) :=
  Real.sqrt (∑ i, ∑ j, Continuity.length (g x)
    (F.vectorPP g w V x (F.leafFrame g w x i) (F.leafFrame g w x j))^2)

def thetaArray (x : Ambient) : AmbientTensor 0 2 :=
  WithLp.toLp 2 fun I => F.theta g w x (Sobolev.axis (I.2 0)) (Sobolev.axis (I.2 1))

def hessianLength (φ : Ambient → ℝ) (x : Ambient) :=
  Continuity.norm₂ (g x) (F.hessianP g w φ x)

end Phase
end Curvature.Initial.ForcedStrip
