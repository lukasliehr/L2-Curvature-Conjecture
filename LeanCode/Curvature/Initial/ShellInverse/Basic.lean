import Curvature.Initial.ShellAngular.Basic
import Curvature.Initial.InverseJets

/-!
# Inversion of the height in a rotating chart

The chart direction is evaluated using the radial extension.
On the chart disk it is exactly the original hemisphere inverse.
The orthogonal basis in the phase may be chosen independently.
-/

open Filter Metric Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellInverse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ horizontal vertical)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open ForcedStrip (Phase)
open SelectedAngular (Seed)
open CutoffData (R)
open InverseJets (Source Target Letter Restricted coordinates arguments xAxis parameterAxis)
open ShellAngular (family)
open OverlapCylinder (shell center)
open Sobolev (axis MultiIndex)
open Continuity (box times)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {η D CL CG : ℝ} {g k : Field} (U : Uniform η D CL CG g k) (B : Frame)
    (i : Index) {l : Plane} {x : Ambient} {w : Sphere}

def angle (i : Index) (l : Plane) := Coercivity.radial (Local.Rotation.inverse i l)

def rep (A : Seed) (i : Index) (p : Source) := A (p.1,angle i p.2)

def region := ball (0:Ambient) (7/4:ℝ) ×ˢ ball (0:Plane) 1

def heightDomain := ball (0:Plane) 1 ×ˢ (Ioo (-2:ℝ) 2 ×ˢ (univ : Set Plane))

theorem open_region : IsOpen region := isOpen_ball.prod isOpen_ball
theorem open_height : IsOpen heightDomain := isOpen_ball.prod (isOpen_Ioo.prod isOpen_univ)

theorem angle_val (hl : l ∈ ball (0:Plane) 1) :
    (angle i l).val = Local.Rotation.inverse i l := by
  obtain ⟨z,_,he⟩ := Local.Rotation.inverse_mem i hl
  rw [angle,← he,Coercivity.radial_unit]

theorem angle_project (hw : w ∈ Local.Rotation.patch 0 i) :
    angle i (Local.Rotation.project i w.val) = w := by
  rw [angle,Local.Rotation.left hw,Coercivity.radial_unit]

theorem last (hl : l ∈ ball (0:Plane) 1) :
    euclideanOperator (Q i l) (axis 2) = (angle i l).val :=
  (RotationCharts.Q_spec i hl).2.2.trans (angle_val i hl).symm

theorem vertical_eq (hl : l ∈ ball (0:Plane) 1) (x : Ambient) :
    vertical (coordinates (Q i) (x,l)) = ⟪x,(angle i l).val⟫ := by
  have hQ := (RotationCharts.Q_spec i hl).1
  have he := Local.height_axis hQ (last i hl)
    (EntireGraph.foot (Q i l) x) (EntireGraph.height (Q i l) x)
  rw [EntireGraph.project hQ] at he
  exact he.symm

include B in
theorem strict {p : Source} (hp : p ∈ region) : p ∈ Strip.Charts.strict (family U i) := by
  have hl := hp.2
  have hi := StripSelection.ball_subset U B (angle i p.2) hp.1
  have ht := (StripSelection.axes_inside U B (RotationCharts.Q_spec i hl).1
    (last i hl) p.1).mp hi
  refine ⟨hl,?_⟩
  rw [Strip.Charts.top,Strip.Charts.height_eq _ hl]
  exact ht

theorem inverse {p : Source} (hp : p ∈ region) :
    (phase U B).u (p.1,angle i p.2) = Strip.Charts.inverse (family U i) p := by
  have hi := StripSelection.ball_subset U B (angle i p.2) hp.1
  rw [Strip.Charts.inverse,Strip.Charts.height_eq _ hp.2]
  exact StripSelection.axes_phase U B (RotationCharts.Q_spec i hp.2).1 (last i hp.2) hi.1

theorem smooth_rep : ContDiffOn ℝ ∞ (rep (R (phase U B)) i) region := by
  have hc := (Strip.Charts.joint_inverse (family U i)).mono
    (show region ⊆ Strip.Charts.strict (family U i) from fun _ hp => strict U B i hp)
  have hz := (Strip.Charts.smooth_z (family U i)).mono
    (show region ⊆ univ ×ˢ (family U i).Λ from fun _ hp => ⟨trivial,hp.2⟩)
  refine (hc.sub hz).congr fun p hp => ?_
  change (phase U B).u (p.1,angle i p.2) - ⟪p.1,(angle i p.2).val⟫ = _
  rw [inverse U B i hp,← vertical_eq i hp.2]
  rfl

theorem smooth_height :
    ContDiffOn ℝ ∞ (family U i).value heightDomain :=
  (Strip.Charts.joint (family U i)).smooth.mono
    fun _ hp => ⟨hp.1,Ioo_subset_Icc_self hp.2.1,hp.2.2⟩

theorem arguments_eq {p : Source} (hp : p ∈ region) :
    arguments (coordinates (Q i)) (rep (R (phase U B)) i) p =
      (p.2,center (phase U B) (angle i p.2) (Q i p.2) p.1) := by
  rw [InverseJets.arguments_apply]
  have hv : vertical (coordinates (Q i) p) = ⟪p.1,(angle i p.2).val⟫ :=
    vertical_eq i hp.2 p.1
  rw [hv,rep,R,add_sub_cancel]
  rfl

theorem arguments_mem {p : Source} (hp : p ∈ region) :
    arguments (coordinates (Q i)) (rep (R (phase U B)) i) p ∈ heightDomain := by
  rw [arguments_eq U B i hp]
  exact ⟨hp.2,(StripSelection.ball_subset U B (angle i p.2) hp.1).2,trivial⟩

theorem identity {p : Source} (hp : p ∈ region) :
    rep (R (phase U B)) i p =
      -(family U i).value (arguments (coordinates (Q i)) (rep (R (phase U B)) i) p) := by
  have hs := strict U B i hp
  have hh := ((Strip.Charts.joint (family U i)).root p
    (Strip.Charts.strict_subset _ hs)).2
  have he := congrArg vertical hh
  rw [Parabolic.Graph.vertical_Φ,Strip.Charts.height] at he
  rw [arguments_eq U B i hp]
  change (phase U B).u (p.1,angle i p.2) - ⟪p.1,(angle i p.2).val⟫ =
    -(family U i).value (p.2,(phase U B).u (p.1,angle i p.2),Strip.Charts.y (family U i) p)
  rw [inverse U B i hp,← vertical_eq i hp.2]
  change Strip.Charts.inverse (family U i) p + (family U i).value
    (p.2,Strip.Charts.inverse (family U i) p,Strip.Charts.y (family U i) p) =
    vertical (coordinates (Q i) (p.1,p.2)) at he
  rw [← he]
  abel

end Curvature.Initial.ShellInverse
