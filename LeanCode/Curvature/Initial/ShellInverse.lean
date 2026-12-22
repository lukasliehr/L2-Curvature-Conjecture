import Curvature.Initial.ShellInverse.Data

/-!
# Mixed derivatives of the inverse remainder on the shell

Step 2 of the shell estimates. Use the same height and the
same angular coordinates as in the direct estimates. The
constant is independent of the family and of the choice of
a frame in each direction.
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

variable {M K : ℝ} {j : ℕ}
    (hη : η ∈ Ioc (0:ℝ) 1) (hM : 0 < M) (hl : l ∈ coords i) (hx : x ∈ shell)
variable (hspeed : OverlapCylinder.Result
      (U.member (Q i l) (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1).graph.solution.f
      (U.member (Q i l) (RotationCharts.Q_spec i (RotationCharts.coords_inside i hl)).1).graph.solution.dt K η)
    (hjet : ∀ n : ℕ, n ≤ j+2 → Restricted (iteratedFDeriv ℝ n (family U i).value
      (l,center (phase U B) (angle i l) (Q i l) x)) (M*η))

include hη hM hl hx hspeed hjet

theorem ordered {n : ℕ} (hn : n ≤ j+2) (v : Fin n → Letter) (hv : InverseJets.weight v ≤ 2) :
    |InverseJets.jet (rep (R (phase U B)) i) (x,l) v| ≤ constant j M * η :=
  (data U B i hη hM hl hx hspeed hjet).bound le_rfl _ hn v hv

theorem mixed {β : MultiIndex 3} {α : MultiIndex 2}
    (hβ : (∑ i, β i) ≤ j) (hα : (∑ i, α i) ≤ 2) :
    |Mixed.derivs xAxis β (Mixed.derivs parameterAxis α (rep (R (phase U B)) i)) (x,l)| ≤
      constant j M * η :=
  (data U B i hη hM hl hx hspeed hjet).mixed open_region (smooth_rep U B i)
    (mem_region i hl hx) hβ hα

end Curvature.Initial.ShellInverse
