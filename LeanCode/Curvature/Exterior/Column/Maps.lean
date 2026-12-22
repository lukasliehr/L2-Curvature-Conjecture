import Curvature.Exterior.Comparison
import Curvature.Registration.SmallGraph.Cylinders

/-!
# Local maps in the comparison construction

For `st:fd094-1:comparison` all differentials are taken within the
actual source column. The model at unit scale uses reflected time.
After the second reflection the pushed normal is future directed in
the original model coordinates.
-/

open Filter Metric Set
open scoped ContDiff
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector point spacePart)
open Einstein.BottomConstraints (domain)
open Sobolev (axis)

def push (f : Fields) (U : Set SpatialVector) (F : X → X) (z : X) :=
  fderivWithin ℝ F (domain f.S U) z (f.T z)

structure Isometry (f : Fields) (U : Set SpatialVector) (G : X → Chart.Form X)
    (F : X → X) : Prop where
  extendsAt : ∀ z ∈ domain f.S U, Coarea.ExtendsAt ∞ (domain f.S U) z F
  metric : ∀ z ∈ domain f.S U, ∀ v w : X,
    f.spacetime z v w = G (F z) (fderivWithin ℝ F (domain f.S U) z v)
      (fderivWithin ℝ F (domain f.S U) z w)

structure UnitMap (f : Fields) (G : X → Chart.Form X) (F : X → X) : Prop
    extends Isometry f (ball 0 1) G F where
  into : MapsTo F (domain f.S (ball 0 1)) (Registration.SmallGraph.cylinder 1 6)
  bottom : ∀ x ∈ ball (0:SpatialVector) 1, F (point 0 x) = point 0 x
  initial : ∀ x ∈ ball (0:SpatialVector) 1, -push f (ball 0 1) F (point 0 x) = axis 0
  close : ∀ z ∈ domain f.S (ball 0 1), ‖-push f (ball 0 1) F z - axis 0‖ ≤ 1/100

structure Piece (f : Fields) (U : Set SpatialVector) (G : X → Chart.Form X)
    (τ : ℝ) (F : X → X) : Prop extends Isometry f U G F where
  into : MapsTo F (domain f.S U) (target τ)
  bottom : ∀ x ∈ U, F (point 0 x) = point 0 x
  initial : ∀ x ∈ U, push f U F (point 0 x) = axis 0
  bounded : ∀ z ∈ domain f.S U, ‖push f U F z‖ ≤ 2
  motion : ∀ z ∈ domain f.S U, ‖F z - point 0 (spacePart z)‖ ≤ 2 * z 0

end Curvature.Exterior.Column
