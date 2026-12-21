import Curvature.Initial.ForcedStrip.VectorTrace.Slots.Difference
import Curvature.Initial.ForcedStrip.VectorTrace.Slots.Differential

/-!
# Components of the traced array on the graph

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). In the normal
component exchange the last two slots. In each tangential component the
remaining antisymmetric difference has the order of the two graph
directions reversed, so subtracting the symmetric planar Hessian from
both terms does not change it.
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

include H hT hsym

theorem J_trace_normal (hs : s ∈ times 2) (y : Plane) :
    let x := F.X w (s,y)
    let X := fun i => column F w s i y
    form (g x) (∑ i, ∑ j, (F.gamma g w s y)⁻¹ i j • J F g w T x (X i) (X j))
      (F.N g w x) =
        ∑ i, ∑ j, (F.gamma g w s y)⁻¹ i j *
          form (g x) (J F g w T x (X i) (F.N g w x)) (X j) := by
  intro x X
  have hx : x ∈ F.S w := F.mem w ⟨hs,trivial⟩
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (J_symm H hT hsym hx (X i) (X j) _)

theorem J_trace_tangent (hs : s ∈ times 2) (y : Plane) (ℓ : Fin 2) :
    let x := F.X w (s,y)
    let X := fun i => column F w s i y
    form (g x) (∑ i, ∑ j, (F.gamma g w s y)⁻¹ i j • J F g w T x (X i) (X j))
      (X ℓ) =
        fderivWithin ℝ (trace g T) (F.S w) x (X ℓ) -
          form (g x) (J F g w T x (X ℓ) (F.N g w x)) (F.N g w x) +
        ∑ i, ∑ j, (F.gamma g w s y)⁻¹ i j *
          form (g x) (J F g w T x (X i) (X ℓ) - J F g w T x (X ℓ) (X i)) (X j) := by
  intro x X
  have hx : x ∈ F.S w := F.mem w ⟨hs,trivial⟩
  have ht := J_trace H hT hs y (X ℓ)
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rw [← ht,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [J_symm H hT hsym hx (X i) (X j) (X ℓ),map_sub,sub_apply]
  dsimp only [x,X]
  ring

end Curvature.Initial.ForcedStrip.VectorTrace
