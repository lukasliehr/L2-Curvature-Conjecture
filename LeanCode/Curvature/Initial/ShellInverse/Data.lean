import Curvature.Initial.ShellInverse.Bounds

/-!
# Height and time data for inverse jets

The centre supplied to the cylinder estimate is literally the
last three coordinates of the inverse argument. The time slope
of the perturbation there is the graph speed minus one.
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

open InverseJets (timeSlope)

def constant (j : ℕ) (M : ℝ) :=
  InverseJets.constant M (2 * scale j) (7/8) (j+2)

theorem constant_pos {M : ℝ} (hM : 0 < M) (j : ℕ) : 0 < constant j M :=
  InverseJets.constant_pos hM _ _ _

variable {M K : ℝ} {j : ℕ}
    (hη : η ∈ Ioc (0:ℝ) 1) (hM : 0 < M) (hl : l ∈ coords i) (hx : x ∈ shell)
local notation "ctr" => center (phase U B) (angle i l) (Q i l) x
variable (hspeed : OverlapCylinder.Result
      (U.member (Q i l) (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1).graph.solution.f
      (U.member (Q i l) (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1).graph.solution.dt K η)


include hx hl

theorem center_mem :
    ctr ∈ Continuity.box 2 ∧
    Φ (U.member (Q i l) (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1).graph.solution.f ctr ∈ shell ∧
    euclideanOperator (Q i l) (Φ (U.member (Q i l) (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1).graph.solution.f ctr) = x := by
  obtain ⟨hz,he,hx'⟩ := OverlapCylinder.inverse_center U B (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1
    (last i (RotationCharts.coords_inside i hl)) hx
  exact ⟨hz,hx',he⟩

include hspeed in
theorem speed :
    7/8 ≤ 1 + timeSlope (family U i).value
      (arguments (coordinates (Q i)) (rep (R (phase U B)) i) (x,l)) := by
  have hp := mem_region i hl hx
  have hc := (smooth_height U i).contDiffAt (open_height.mem_nhds (arguments_mem U B i hp))
  have hz : ctr ∈ box 2 := (center_mem U B i hl hx).1
  have hi := OverlapCylinder.inside U B (w := angle i l) hx
  have hm : times 2 ∈ 𝓝 (ctr).1 :=
    mem_of_superset (isOpen_Ioo.mem_nhds hi.2) Ioo_subset_Icc_self
  have ht := ((hspeed.time hz).hasDerivAt hm).deriv
  have he (s : ℝ) : (family U i).value (l,s,(ctr).2) =
      Parabolic.Continuation.remainder (U.member (Q i l) (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1).graph.solution.f (s,(ctr).2) := by
    rw [← ShellAngular.r_value]
    exact congrFun (ShellAngular.r_eq U i (RotationCharts.coords_inside i hl)) _
  have hb : |(U.member (Q i l) (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1).graph.solution.dt ctr - 1| ≤ 1/128 :=
    (le_add_of_nonneg_left (by positivity)).trans ((hspeed.bound _ hz).trans hspeed.small)
  rw [InverseJets.timeSlope_eq hc,arguments_eq U B i hp]
  change 7/8 ≤ 1 + deriv (fun s => (family U i).value (l,s,(ctr).2)) (ctr).1
  rw [funext he,ht]
  linarith only [(abs_le.mp hb).1]

include hspeed hη hM

theorem data (hjet : ∀ n : ℕ, n ≤ j+2 →
    Restricted (iteratedFDeriv ℝ n (family U i).value
      (l,center (phase U B) (angle i l) (Q i l) x)) (M*η)) :
    InverseJets.Data (j+2) M (2 * scale j) (7/8) η (x,l) (coordinates (Q i))
      (rep (R (phase U B)) i) (family U i).value := by
  have hp := mem_region i hl hx
  have hL := zero_lt_one.trans_le (scale_one j)
  have hcoord : ContDiffAt ℝ ∞ (coordinates (Q i)) (x,l) :=
    (InverseJets.coordinates_smooth (RotationCharts.Q_smooth i)).contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial,hp.2⟩)
  have he := (open_region.eventually_mem hp).mono (fun p hp' => identity U B i hp')
  have ho : ∀ n ≤ j+2, Restricted (iteratedFDeriv ℝ n (family U i).value
      (arguments (coordinates (Q i)) (rep (R (phase U B)) i) (x,l))) (M*η) :=
    Eq.mpr (congrArg (fun y : Target => ∀ n ≤ j+2, Restricted
      (iteratedFDeriv ℝ n (family U i).value y) (M*η)) (arguments_eq U B i hp)) hjet
  exact ⟨hM,mul_pos zero_lt_two hL,by norm_num,hη,hcoord,(smooth_rep U B i).contDiffAt
    (open_region.mem_nhds hp),(smooth_height U i).contDiffAt
    (open_height.mem_nhds (arguments_mem U B i hp)),he,speed U B i hl hx hspeed,ho,
    coordinate_bound i j hl hx⟩

end Curvature.Initial.ShellInverse
