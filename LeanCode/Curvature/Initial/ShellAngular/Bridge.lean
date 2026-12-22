import Curvature.Initial.ShellAngular.Estimate
import Curvature.Initial.ConnectionTrace.Metric
import Curvature.Initial.StripSelection.Joint

/-!
# The graph relation on the actual rotating family

A graph in any orthogonal frame at the chosen direction has
the same physical inverse time as the selected graph. This
gives both germs of the implicit equation on the open strip.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellAngular
open Continuity (times box)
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


open Continuity (times box)
open AngularDecay.ArcChart (flat)
open SelectedRound (extension)
open Coercivity (radial_unit)
open StripSelection (axes_region axes_phase)
open Continuity.Transport (transpose_left transpose_right)
variable {η D CL CG : ℝ} {g k : Field} (U : Uniform η D CL CG g k)
    (i : Index) {l : Plane} {w : Sphere} {z : Label}

local notation "T" => spin i
local notation "Q₀" => Q i l
local notation "f₀" => fun z => r U i z l
local notation "p₀" => flat z
local notation "Φ₀" => moving (spin i) (flat z) (r U i z) l


def linear (i : Index) (l : Plane) := (spin i l).comp flat

theorem linear_lower (hl : l ∈ ball (0:Plane) 1) (a : Label) : ‖a‖ ≤ ‖linear i l a‖ := by
  change ‖a‖ ≤ ‖euclideanOperator (Q i l) (point a.2 a.1)‖
  rw [Local.norm_map (RotationCharts.Q_spec i hl).1,Prod.norm_def]
  apply max_le
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Parabolic.Graph.point_norm_sq,Real.norm_eq_abs,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Parabolic.Graph.point_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem linear_onto (hl : l ∈ ball (0:Plane) 1) : Function.Surjective (linear i l) := by
  intro v
  obtain ⟨y,hy⟩ := (Local.iso (RotationCharts.Q_spec i hl).1).surjective v
  refine ⟨(vertical y,horizontal y),?_⟩
  change euclideanOperator (Q i l) (point (horizontal y) (vertical y)) = v
  rw [Parabolic.Graph.point_split]
  exact hy

theorem clock_eq (hl : l ∈ ball (0:Plane) 1)
    (hw : Local.Rotation.inverse i l = w.val) : linear i l clock = w.val := by
  change euclideanOperator (Q i l) (point 0 1) = w.val
  rw [ConnectionTrace.point_vertical_smul,one_smul]
  exact (RotationCharts.Q_spec i hl).2.2.trans hw

theorem angle_smooth (hl : l ∈ ball (0:Plane) 1) (hz : z ∈ box 2) :
    ContDiffAt ℝ ∞ (r U i z) l := by
  have hh : ContDiffOn ℝ ∞ (fun t => (family U i).value (t,z)) (ball (0:Plane) 1) :=
    (family U i).regularity.1.comp (contDiffOn_id.prodMk contDiffOn_const)
      fun _ ht => ⟨ht,hz⟩
  exact (hh.congr (fun t _ => r_value U i z t)).contDiffAt (isOpen_ball.mem_nhds hl)

theorem shifted_eq (hl : l ∈ ball (0:Plane) 1) (z : Label) :
    shifted (flat z) (r U i z) l =
      Φ (U.member (Q i l) (RotationCharts.Q_spec i hl).1).graph.solution.f z := by
  rw [shifted,← ConnectionTrace.point_vertical_smul]
  change pointMap (z.2,z.1) + pointMap (0,r U i z l) = _
  rw [← map_add,Prod.mk_add_mk,add_zero,r,add_sub_cancel,height_eq U i hl]
  rfl

theorem flat_graph_eq (hl : l ∈ ball (0:Plane) 1)
    (hw : Local.Rotation.inverse i l = w.val) (z : Label) :
    flatGraph (linear i l) w (fun z => r U i z l) z =
      joint (spin i) (flat z) (r U i z) l := by
  have he : spin i l (axis 2) = w.val := (RotationCharts.Q_spec i hl).2.2.trans hw
  change (spin i l (flat z) + r U i z l • w.val,w.val) =
    (spin i l (flat z + r U i z l • axis 2),spin i l (axis 2))
  rw [map_add,map_smul,he]

variable (B : Frame)

theorem graph_relation (hl : l ∈ ball (0:Plane) 1) (hw : Local.Rotation.inverse i l = w.val)
    (hz : z ∈ strip (Ioo (-2:ℝ) 2)) :
    Φ₀ ∈ (phase U B).inside w ∧ r U i z l + R (phase U B) (Φ₀,w) = 0 := by
  let a := U.member (Q i l) (RotationCharts.Q_spec i hl).1
  let f := a.graph.solution.f
  have hQ := (RotationCharts.Q_spec i hl).1
  have hw' := (RotationCharts.Q_spec i hl).2.2.trans hw
  have hb : z ∈ box 2 := ⟨Ioo_subset_Icc_self hz.1,trivial⟩
  have he : Φ₀ = euclideanOperator (Q i l) (Φ f z) := by
    rw [moving,shifted_eq U i hl]
    rfl
  have hx : Φ₀ ∈ (phase U B).S w := by
    rw [he,axes_region U B hQ hw',transpose_left hQ]
    exact ⟨z,hb,rfl⟩
  have ht : (phase U B).u (Φ₀,w) = z.1 := by
    rw [axes_phase U B hQ hw' hx,Strip.Charts.physical,Function.comp_apply,he,transpose_left hQ]
    obtain ⟨s,y⟩ := z
    have hu := (WithTop.coe_le_coe.mpr hb.1.2).trans_lt a.later
    rw [← GraphExtension.Phi_at (f := f) hb.1.1 y]
    exact Strip.Charts.identity a.graph hu y
  refine ⟨⟨hx,ht.symm ▸ hz.1⟩,?_⟩
  have hi : ⟪Φ₀,w.val⟫ = f z := by
    rw [he]
    exact Local.height_axis hQ hw' z.2 (f z)
  rw [R,ht,hi,r,height_eq U i hl]
  change (f z - z.1) + (z.1 - f z) = 0
  ring

theorem joint_zero (hl : l ∈ ball (0:Plane) 1) (hz : z ∈ strip (Ioo (-2:ℝ) 2)) :
    r U i z l + extension (R (phase U B)) (joint (spin i) (flat z) (r U i z) l) = 0 := by
  obtain ⟨w,_,hw⟩ := Local.Rotation.inverse_mem i hl
  have he : pole (spin i) l = w.val := (RotationCharts.Q_spec i hl).2.2.trans hw.symm
  change r U i z l + R (phase U B) (Φ₀,Coercivity.radial (pole (spin i) l)) = 0
  rw [he,radial_unit]
  exact (graph_relation U i B hl hw.symm hz).2

end Curvature.Initial.ShellAngular
