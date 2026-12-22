import Curvature.Initial.ShellRound.Norm

/-!
# Round and Cartesian shell bounds before the cutoff

Step 3 of `st:initial-cont:cartesian-buffer:derivatives`. The two
angular arguments range over the actual orthonormal frame. Keep
one common constant for all three angular orders, for both the
individual entries and the full Hilbert norm.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.ShellRound
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedAngular (Seed)
open CutoffData (R)
open InverseJets (Source Target Letter Restricted coordinates arguments xAxis parameterAxis)
open ShellAngular (family)
open OverlapCylinder (shell center)
open Sobolev (axis directional)
open ShellInverse (angle rep)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {V : Seed} {w : Sphere} {x : Ambient} {j l : ℕ}

open Local.Rotation (project)
open RotationCharts (K)

def constant (j : ℕ) (M : ℝ) :=
  2 * √((3:ℝ)^j) * (factor * ShellInverse.constant j M)

theorem constant_pos {M : ℝ} (hM : 0 < M) (j : ℕ) : 0 < constant j M := by
  have hh := ShellInverse.constant_pos hM j
  have hf := zero_lt_one.trans_le factor_one
  unfold constant
  positivity

variable {η D CL CG : ℝ} {g k : Field} (U : Uniform η D CL CG g k) (B : Frame)
    (i : Index) {M A : ℝ} (hη : η ∈ Ioc (0:ℝ) 1) (hM : 0 < M)
    (hw : w ∈ K i) (hx : x ∈ shell)

theorem coords_mem (hw : w ∈ K i) : project i w.val ∈ coords i :=
  ⟨w,hw,rfl⟩

abbrev member (hw : w ∈ K i) := U.member (Q i (project i w.val))
  (RotationCharts.Q_spec i (RotationCharts.coords_inside i (coords_mem i hw))).1

variable (hspeed : OverlapCylinder.Result (member U i hw).graph.solution.f
    (member U i hw).graph.solution.dt A η)
    (hjet : ∀ n : ℕ, n ≤ j+2 → Restricted (iteratedFDeriv ℝ n (family U i).value
      (project i w.val,center (phase U B) w (Q i (project i w.val)) x)) (M*η))

include hη hM hw hx hspeed hjet

theorem chart_bound : ChartBound (rep (R (phase U B)) i) x (project i w.val) j
    (ShellInverse.constant j M * η) := by
  intro n hn v hv
  refine ShellInverse.ordered U B i hη hM (coords_mem i hw) hx hspeed ?_ hn v hv
  rw [ShellInverse.angle_project i (RotationCharts.inside i hw)]
  exact hjet

theorem raw_entry (hl : l ≤ 2) (b : Fin j → Fin 3) (a : Fin l → Fin 2) :
    |entry (R (phase U B)) w b a x| ≤ factor * (ShellInverse.constant j M * η) :=
  component_bound i (fun _ hy => smooth_R U B hy) (ShellInverse.smooth_rep U B i)
    (RotationCharts.inside i hw) (by linarith only [hx.2])
    (chart_bound U B i hη hM hw hx hspeed hjet)
    (mul_nonneg (ShellInverse.constant_pos hM j).le hη.1.le) hl b a

theorem length_bound (hl : l ≤ 2) :
    length (R (phase U B)) w j l x ≤ constant j M * η := by
  have ht := raw_entry U B i hη hM hw hx hspeed hjet hl
  have hh := zero_le_one.trans factor_one
  refine (length_le (mul_nonneg hh (mul_nonneg (ShellInverse.constant_pos hM j).le hη.1.le))
    hl ht).trans_eq ?_
  unfold constant
  ring

theorem entry_bound (hl : l ≤ 2) (b : Fin j → Fin 3) (a : Fin l → Fin 2) :
    |entry (R (phase U B)) w b a x| ≤ constant j M * η :=
  (entry_le_length _ _ b a _).trans (length_bound U B i hη hM hw hx hspeed hjet hl)

end Curvature.Initial.ShellRound
