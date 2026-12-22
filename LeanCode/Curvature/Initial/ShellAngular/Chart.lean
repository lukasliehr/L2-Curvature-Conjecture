import Curvature.Initial.ShellAngular.Bridge
import Curvature.Initial.OverlapSpatial.Graph

/-!
# Both implicit identities on an interior graph point

At the base parameter, apply the label calculation using the
actual height speed. In the moving chart use only the size of
the angular derivatives at that base direction.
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

local notation "c₀" => 1 + fderiv ℝ (fun y => r U i y l) z clock
variable (B : Frame) {M D₀ : ℝ} (hl : l ∈ coords i) (hw : Local.Rotation.inverse i l = w.val)
abbrev selectedHeight (hl : l ∈ coords i) :=
  (U.member (Q i l) (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1).graph.solution.f

abbrev selectedSpeed (hl : l ∈ coords i) :=
  (U.member (Q i l) (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1).graph.solution.dt

variable (hG : OverlapCylinder.Result (selectedHeight U i hl) (selectedSpeed U i hl) D₀ η)
    (hA : Bounds (phase U B) w M η) (hm : 0 ≤ M * η)
    (hz : z ∈ strip (Ioo (-2:ℝ) 2))

include hl hw hG hA hm hz

theorem spatial :
    Spatial (R (phase U B)) Φ₀ w (M*η) (linear i l) (fun y => r U i y l) z := by
  have hℓ := RotationCharts.coords_inside i hl
  have ha := graph_relation U i B hℓ hw hz
  have ho : IsOpen (strip (Ioo (-2:ℝ) 2)) := isOpen_Ioo.prod isOpen_univ
  have hv := flat_graph_eq U i hℓ hw z
  have ht := (spin_at i hl hw).value
  refine ⟨hA.pointwise (StripSelection.s2 U B) ha.1 hm,linear_onto i hℓ,linear_lower i hℓ,
    clock_eq i hℓ hw,?_,hv.trans (Prod.ext rfl ht),?_,?_⟩
  · rw [r_eq U i hℓ]
    exact (OverlapSpatial.graph hG).smooth.contDiffAt (ho.mem_nhds hz)
  · rw [r_eq U i hℓ]
    have he := OverlapSpatial.time_eq hG hz
    change 1 + Parabolic.Interior.dt (remainder (selectedHeight U i hl)) z ∈ Icc (1/2:ℝ) 2
    rw [he,add_sub_cancel]
    exact hG.speed ⟨Ioo_subset_Icc_self hz.1,trivial⟩
  filter_upwards [ho.mem_nhds hz] with y hy
  rw [flat_graph_eq U i hℓ hw]
  exact joint_zero U i B hℓ hy

theorem parameter (hp : ‖shifted (flat z) (r U i z) l‖ ≤ 2) :
    Parameter (R (phase U B)) Φ₀ w (M*η) rotationCost c₀
      (spin i) (flat z) (r U i z) l := by
  have hℓ := RotationCharts.coords_inside i hl
  have hs := spatial U i B hl hw hG hA hm hz
  have ht := spin_at i hl hw
  refine ⟨hs.control,ht,angle_smooth U i hℓ ⟨Ioo_subset_Icc_self hz.1,trivial⟩,
    hp,hs.speed,hs.lapse,Prod.ext rfl ht.value,?_⟩
  filter_upwards [isOpen_ball.mem_nhds hℓ] with m hm
  exact joint_zero U i B hm hz

end Curvature.Initial.ShellAngular
