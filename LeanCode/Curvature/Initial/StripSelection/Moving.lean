import Curvature.Initial.StripSelection.Domain
import Curvature.Initial.RotationCharts.Basic

/-!
# Inverse time in the six rotating charts

Construct the smooth moving frames on the smaller hemispheres
and identify their strict and closed graph domains with the
corresponding sets for any fixed selection of horizontal axes.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.StripSelection
open Parabolic.Graph (Field Ambient Label Plane Φ strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open ForcedStrip (Phase S2)
open Continuity (times box Incoming)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis)
open Local (rotate)
open Strip (Uniform Directional)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {e D CL CG : ℝ} {g k : Field}
open Local.Rotation (Index chartDomain project project_smooth)
open Local.RotationCover (small)
open Strip.Charts (closed strict)
open Parabolic.Graph (vertical horizontal)
open Continuity (region)

variable (U : Uniform e D CL CG g k) (B : Frame)
variable {i : Index} {w : Sphere} {x : Ambient}

def window (i : Index) := chartDomain i (small.U i)
abbrev axes := RotationCharts.Q

theorem axes_valid (i : Index) (y : Plane) (hy : y ∈ window i) :
    (axes i y)ᵀ * axes i y = 1 ∧ euclideanOperator (axes i y) (axis 2) =
      Local.Rotation.inverse i y :=
  ⟨(RotationCharts.Q_spec i hy.1).1,(RotationCharts.Q_spec i hy.1).2.2⟩

theorem smooth_axes (i : Index) : ContDiffOn ℝ ∞ (axes i) (window i) :=
  (RotationCharts.Q_smooth i).mono inter_subset_left

def family (i : Index) :=
  U.chartFamily (window i) (Local.Rotation.open_chartDomain i (small.open_set i))
    (axes i) (fun y hy => (axes_valid i y hy).1) (smooth_axes i)

theorem site_mem (hw : w ∈ small.U i) :
    project i w.val ∈ window i ∧ Local.Rotation.inverse i (project i w.val) = w.val := by
  have hh : w ∈ Local.Rotation.patch 0 i :=
    Local.Rotation.narrow i (subset_closure hw)
  have he := Local.Rotation.left hh
  exact ⟨⟨Local.Rotation.project_ball hh,w,hw,he.symm⟩,he⟩

theorem projected_last (hw : w ∈ small.U i) :
    euclideanOperator (axes i (project i w.val)) (axis 2) = w.val :=
  (axes_valid _ _ (site_mem hw).1).2.trans (site_mem hw).2

theorem closed_iff (hw : w ∈ small.U i) (x : Ambient) :
    (x,project i w.val) ∈ closed (family U i) ↔ x ∈ (phase U B).S w := by
  have hl : project i w.val ∈ (family U i).Λ := (site_mem hw).1
  have hQ := (axes_valid _ _ (site_mem hw).1).1
  have hp := Continuity.incoming_prefix (U.member _ hQ).graph
    (right_mem_Icc.mpr (by norm_num)) (U.member _ hQ).later
  rw [closed,mem_setOf,and_iff_right hl,Strip.Charts.top,
    Strip.Charts.height_eq _ hl,axes_region U B hQ (projected_last hw),hp.mem_region]
  rfl

theorem strict_iff (hw : w ∈ small.U i) (x : Ambient) :
    (x,project i w.val) ∈ strict (family U i) ↔ x ∈ (phase U B).inside w := by
  have hl : project i w.val ∈ (family U i).Λ := (site_mem hw).1
  have hQ := (axes_valid _ _ (site_mem hw).1).1
  rw [strict,mem_setOf,and_iff_right hl,Strip.Charts.top,
    Strip.Charts.height_eq _ hl,axes_inside U B hQ (projected_last hw)]
  rfl

theorem inverse_eq (hw : w ∈ small.U i) (hx : x ∈ (phase U B).S w) :
    (phase U B).u (x,w) = Strip.Charts.inverse (family U i) (x,project i w.val) := by
  have hl : project i w.val ∈ (family U i).Λ := (site_mem hw).1
  rw [Strip.Charts.inverse,Strip.Charts.height_eq _ hl]
  exact axes_phase U B (axes_valid _ _ (site_mem hw).1).1 (projected_last hw) hx

end Curvature.Initial.StripSelection
