import Curvature.Initial.ForcedStrip.VectorTrace.Slots.Algebra
import Curvature.Initial.ForcedStrip.LapseMultipliers.Split

/-!
# Graph trace and ambient trace

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Express the
trace in the two orthonormal tangent directions in terms of the two
graph columns and the inverse of their actual Gram matrix.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form form_symm field Mat)
open Continuity (frame times box)
open Sobolev (axis)

set_option maxHeartbeats 450000

variable {P : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient} {s : ℝ} {T : Ambient → AmbientTensor 0 2}

variable (H : Datum P CL ε g k F) (hT : Regular (F.S w) T)
    (hsym : ∀ x ∈ F.S w, ∀ v z, covTwo (T x) v z = covTwo (T x) z v)
    (hx : x ∈ F.S w)

include H

theorem leafFrame_trace (hs : s ∈ times 2) (y : Plane) (A : Chart.Form Ambient) :
    (∑ i, A (F.leafFrame g w (F.X w (s,y)) i) (F.leafFrame g w (F.X w (s,y)) i)) =
      ∑ i, ∑ j, (F.gamma g w s y)⁻¹ i j *
        A (F.push w s y (axis i)) (F.push w s y (axis j)) := by
  have hp := EntireGraph.induced_pos (F.orthogonal w) H.ambient.data.positive
    (fun z => F.f w (s,z)) y
  have hz : (s,y) ∈ box 2 := ⟨hs,trivial⟩
  simp only [Phase.leafFrame,F.u_X w hz,F.foot_X]
  exact plane_trace hp (A.bilinearComp (F.push w s y) (F.push w s y))

theorem graph_trace (hs : s ∈ times 2) (y : Plane) (A : Chart.Form Ambient) :
    let x := F.X w (s,y)
    (∑ i, ∑ j, (F.gamma g w s y)⁻¹ i j *
      A (F.push w s y (axis i)) (F.push w s y (axis j))) =
        (∑ i, A (frame (g x) i) (frame (g x) i)) - A (F.N g w x) (F.N g w x) := by
  have hz : (s,y) ∈ box 2 := ⟨hs,trivial⟩
  dsimp only
  rw [← leafFrame_trace H hs y A,LapseMultipliers.split H (F.mem w hz) A,add_sub_cancel_right]

end Curvature.Initial.ForcedStrip.VectorTrace
