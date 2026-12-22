import Curvature.Initial.RotationCharts
import Curvature.Initial.StripSelection.Basic
import Curvature.Initial.SelectedCutoff
import Curvature.Initial.Bounds.Graphs

/-!
# A Borel horizontal frame in the six compact rotation charts

For `st:initial-cont:cartesian-buffer:leaves`, use the first
compact patch containing the direction. Each frame extends
smoothly to an open neighbourhood of its own compact patch.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.GluedLeaves
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope vertical horizontal)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open SelectedCutoff (cost cost_nonneg)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open GlobalHeight (height Y inverse)
open RicciCoordinates (form)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {L C ε : ℝ} {w : Sphere} {x : Ambient} {g : Field} {u : Seed}

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

open Local.Rotation (Index project)
open RotationCharts (K Q)
open scoped Classical

def enumerate (n : ℕ) : Index := (Fintype.equivFinOfCardEq RotationCharts.six).symm
  ⟨n % 6,Nat.mod_lt _ (by decide)⟩

theorem cover (w : Sphere) : ∃ n : ℕ, w ∈ K (enumerate n) := by
  obtain ⟨i,hi⟩ := RotationCharts.cover w
  let e := Fintype.equivFinOfCardEq RotationCharts.six
  have he : enumerate (e i).val = i := by
    unfold enumerate
    refine Eq.trans (congrArg e.symm (Fin.ext (Nat.mod_eq_of_lt (e i).isLt))) ?_
    exact e.symm_apply_apply i
  exact ⟨_,he.symm ▸ hi⟩

def index (w : Sphere) := enumerate (Nat.find (cover w))

theorem mem (w : Sphere) : w ∈ K (index w) := Nat.find_spec (cover w)

private def candidate (i : Index) (w : Sphere) := Q i (project i w.val)

private theorem continuous (i : Index) : ContinuousOn (candidate i) (K i) :=
  (RotationCharts.Q_smooth i).continuousOn.comp
    ((Local.Rotation.project_smooth i).continuous.comp continuous_subtype_val).continuousOn
    (fun w hw => RotationCharts.coords_inside i ⟨w,hw,rfl⟩)

theorem rotation (w : Sphere) :
    (candidate (index w) w)ᵀ * candidate (index w) w = 1 ∧
    (candidate (index w) w).det = 1 ∧
    euclideanOperator (candidate (index w) w) (axis 2) = w.val := by
  obtain ⟨he,h⟩ := RotationCharts.rotation (index w)
    (subset_closure (RotationCharts.subset _ (mem w)))
  unfold candidate
  rw [he]
  exact h

def frame : Frame :=
  ⟨fun w => candidate (index w) w,fun w => (rotation w).1,fun w => (rotation w).2.2⟩

theorem orientation (w : Sphere) : (frame.Q w).det = 1 := (rotation w).2.1

theorem measurable_frame : @Measurable Sphere Matrix3 _ (borel Matrix3) frame.Q := by
  letI : MeasurableSpace Matrix3 := borel Matrix3
  letI : BorelSpace Matrix3 := ⟨rfl⟩
  let q := fun n => (K (enumerate n)).piecewise (candidate (enumerate n)) (fun _ => 0)
  have hm (n : ℕ) : Measurable (q n) :=
    (continuous _).measurable_piecewise continuousOn_const (RotationCharts.compact _).measurableSet
  have h : Measurable (fun w => q (Nat.find (cover w)) w) :=
    Measurable.find (f := q) (p := fun n w => w ∈ K (enumerate n)) hm
      (fun _ => (RotationCharts.compact _).measurableSet) cover
  have he : (fun w => q (Nat.find (cover w)) w) = frame.Q := by
    funext w
    exact piecewise_eq_of_mem _ _ _ (mem w)
  rwa [he] at h

end Curvature.Initial.GluedLeaves
