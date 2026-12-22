import Curvature.Initial.OverlapCylinder
import Curvature.Initial.RotationCharts
import Curvature.Initial.SelectedAngular.Global

/-!
# Height variations on the normalized shell

Lemma 49.37 (`st:a19-angular-cap:collar`). Use the whole open
rotation chart for differentiation, with uniform constants on
the smaller compact coordinate image. The assumption controls
the four operator norms at one direction only.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellAngular
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope strip horizontal vertical)
open Parabolic.Continuation (remainder)
open Parabolic.Interior (Event)
open OverlapCylinder (ℓ)
open Extension.Classical (Matrix3)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open ForcedStrip (Phase)
open SelectedAngular (Seed pointSize hessian mixed secondSize mixedSize)
open CutoffData (R)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


def Bounds (F : Phase) (w : Sphere) (M η : ℝ) : Prop :=
  ∀ x ∈ F.inside w,
    ‖Optical.Dx (R F) w x‖ₑ + ‖Optical.angular (R F) w x‖ₑ +
      secondSize (R F) w x + mixedSize (R F) w x ≤ ENNReal.ofReal (M * η)

theorem of_pointSize {F : Phase} {w : Sphere} {M η : ℝ}
    (h : ∀ x ∈ F.inside w, pointSize (R F) w x ≤ ENNReal.ofReal (M * η)) :
    Bounds F w M η := by
  intro x hx
  refine le_trans ?_ (h x hx)
  unfold pointSize
  rw [add_comm (‖Optical.Dx _ _ _‖ₑ),add_right_comm _ (‖Optical.Dx _ _ _‖ₑ)]
  exact add_le_add (add_le_add (add_le_add le_add_self le_rfl) le_rfl) le_rfl

variable {η D CL CG : ℝ} {g k : Field} (U : Uniform η D CL CG g k)
    (i : Index) {l : Plane} {w : Sphere} {z : Label}

def family := U.chartFamily (ball 0 1) isOpen_ball (Q i)
  (fun _ hl => (RotationCharts.Q_spec i hl).1) (RotationCharts.Q_smooth i)

def height (z : Label) (l : Plane) := Strip.Charts.height (family U i) l z

def r (z : Label) (l : Plane) := height U i z l - z.1

def v (l : Plane) (j : Fin 2) (z : Label) :=
  fderiv ℝ (r U i z) l (axis j)

def second (l : Plane) (j k : Fin 2) (z : Label) :=
  fderiv ℝ (fderiv ℝ (r U i z)) l (axis k) (axis j)

theorem height_eq (hl : l ∈ ball (0:Plane) 1) (z : Label) :
    height U i z l = (U.member (Q i l) (RotationCharts.Q_spec i hl).1).graph.solution.f z :=
  congrFun (Strip.Charts.height_eq (family U i) hl) z

theorem r_eq (hl : l ∈ ball (0:Plane) 1) :
    (fun z => r U i z l) =
      remainder (U.member (Q i l) (RotationCharts.Q_spec i hl).1).graph.solution.f := by
  funext z
  rw [r,height_eq U i hl]
  rfl

theorem r_value (z : Label) (l : Plane) : r U i z l = (family U i).value (l,z) := by
  rw [r,height,Strip.Charts.height,add_sub_cancel_left]

end Curvature.Initial.ShellAngular
