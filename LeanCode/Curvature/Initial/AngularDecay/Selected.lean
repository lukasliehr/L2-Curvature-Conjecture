import Curvature.Initial.AngularDecay.Parameters
import Curvature.Initial.StripSelection.Moving

/-!
# The angular chart of the selected strip

The moving frame can be chosen independently of the fixed frame
used to define the phase. Equality of the physical inverses and
their domains identifies the graph on the full joint interior.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Matrix
open StripSelection (Frame axes window family phase axes_valid smooth_axes site_mem projected_last)
open Local.Rotation (Index project project_smooth)
open Local.RotationCover (small)
open Parabolic.Graph (point)
open Strip (Uniform)

variable {e D CL CG : ℝ} (U : Uniform e D CL CG g k) (B : Frame)

private theorem selected_inverse {i : Index} (h : w ∈ small.U i)
    {z : Label} (hz : z ∈ interior) :
    let l := project i w.val
    let x := euclideanOperator (axes i l) (point z.2 (z.1 + (family U i).value (l,z)))
    x ∈ (phase U B).S w ∧ (phase U B).u (x,w) = z.1 := by
  intro l x
  have hl : l ∈ (family U i).Λ := (site_mem h).1
  have hQ := (axes_valid i l hl).1
  let v := U.member (axes i l) hQ
  have hx : x = euclideanOperator (axes i l) (Φ v.graph.solution.f z) := by
    change euclideanOperator _ (point _ (Strip.Charts.height (family U i) l z)) = _
    rw [Strip.Charts.height_eq _ hl]
    rfl
  have hm : x ∈ (phase U B).S w := by
    rw [StripSelection.axes_region U B hQ (projected_last h),hx,
      Continuity.Transport.transpose_left hQ]
    exact ⟨z,interior_sub hz,rfl⟩
  refine ⟨hm,?_⟩
  rw [StripSelection.axes_phase U B hQ (projected_last h) hm,
    Strip.Charts.physical,Function.comp_apply,hx,Continuity.Transport.transpose_left hQ]
  have ht := (WithTop.coe_le_coe.mpr (interior_sub hz).1.2).trans_lt v.later
  have he := Strip.Charts.identity v.graph ht z.2
  rw [GraphExtension.Phi_at (interior_sub hz).1.1] at he
  exact he

def selectedIn (d : Direction w) (i : Index) (hw : w ∈ small.U i) :
    ArcChart (phase U B) w d := by
  let τ := fun t => project i (d.arc t).val
  let J := d.arc ⁻¹' small.U i
  have hJ : Curve.Data J (window i) τ := by
    refine ⟨(small.open_set i).preimage d.arc_continuous,
      Local.Rotation.open_chartDomain i (small.open_set i),?_,
      ((project_smooth i).comp d.arc_smooth).contDiffOn,fun _ ht => (site_mem ht).1⟩
    change d.arc 0 ∈ small.U i
    rwa [d.arc_zero]
  have h := Strip.Charts.joint (family U i)
  have hc := Curve.weight_of_bounds hJ.open_Λ (hJ.maps hJ.zero)
    (r := (family U i).value) h.smooth h.weighted
  exact Curve.chart hJ hc (axes i) (smooth_axes i) (fun _ hl => (axes_valid _ _ hl).1)
    (fun _ ht => projected_last (i := i) ht)
    (fun _ ht _ hz => selected_inverse U B (i := i) ht hz)

def selected (d : Direction w) : ArcChart (phase U B) w d :=
  selectedIn U B d (small.cover w).choose (small.cover w).choose_spec

end Curvature.Initial.AngularDecay
