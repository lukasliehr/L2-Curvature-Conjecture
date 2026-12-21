import Curvature.Initial.ForcedStrip.VectorTrace.Slots.Frame
import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Tensor

/-!
# Differentiating the normal slot and metric trace

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). The normal
argument of the original form varies along the graph. The derivative
of the scalar trace contracts the covariant derivative in both slots
with the fixed ambient metric.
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

theorem J_pair (w : Sphere) (T : Ambient → AmbientTensor 0 2) (x Y L Z : Ambient) :
    form (g x) (J F g w T x Y L) Z = covTwo (F.tensorD g w T x Y) L Z :=
  sharp_pair (H.ambient.data.positive x) _ L Z

include hx in
theorem tangent_normal_derivative (Y : Ambient) (hY : F.du w x Y = 0) :
    form (g x) (F.vectorD g w (F.N g w) x Y) (F.N g w x) = 0 ∧
    F.vectorD g w (F.N g w) x Y = F.shape g w x Y := by
  have hn : form (g x) Y (F.N g w x) = 0 := by
    have hh := F.projected_unit H.ambient.data.positive w x Y
      (H.inverse.unit H.ambient.data.positive w hx)
    rwa [F.projection_fixed w H.ambient.data.positive H.inverse hx Y hY] at hh
  have hh := H.vectorD_normal hx Y
  rw [hn,zero_smul,add_zero] at hh
  refine ⟨?_,hh⟩
  rw [hh,F.shape_pair H.ambient.data.positive]
  exact (F.theta_normal H.ambient.data.positive w H.inverse hx Y).2

include hT hx

include hsym in
theorem J_symm (Y L Z : Ambient) :
    form (g x) (J F g w T x Y L) Z = form (g x) (J F g w T x Y Z) L := by
  simp only [J_pair H,covTwo_tensorD]
  rw [tensor_partial_symm hT hx hsym Y L Z,hsym x hx L,hsym x hx _ Z]
  ring

theorem J_normal_pair (Y : Ambient) (hY : F.du w x Y = 0) (Z : Ambient) :
    form (g x) (J F g w T x Y (F.N g w x)) Z =
      covOne (F.tensorD g w (normalForm F g w T) x Y) Z -
        covTwo (T x) (F.shape g w x Y) Z := by
  have hh := (tangent_normal_derivative H hx Y hY).2
  rw [J_pair H,covTwo_tensorD,covOne_tensorD,normalForm_deriv H hT hx Y Z,
    normalForm_apply,← hh,Phase.vectorD,map_add,add_apply]
  ring

theorem J_normal (Y : Ambient) (hY : F.du w x Y = 0) :
    J F g w T x Y (F.N g w x) =
      (form (g x)).inverse (covOne (F.tensorD g w (normalForm F g w T) x Y) -
        covTwo (T x) (F.shape g w x Y)) := by
  have hi := RicciCoordinates.form_invertible (H.ambient.data.positive x).det_pos.ne'
  apply hi.injective
  rw [hi.self_apply_inverse]
  ext1 Z
  exact J_normal_pair H hT hx Y hY Z

theorem J_trace_ambient (Y : Ambient) :
    fderivWithin ℝ (trace g T) (F.S w) x Y =
      ∑ i, form (g x) (J F g w T x Y (frame (g x) i)) (frame (g x) i) := by
  simp only [J_pair H]
  rw [frame_form (H.ambient.data.positive x),trace_deriv H hT hx Y]
  simp only [covTwo_tensorD]

omit hx in
theorem J_trace (hs : s ∈ times 2) (y : Plane) (Y : Ambient) :
    let x := F.X w (s,y)
    (∑ i, ∑ j, (F.gamma g w s y)⁻¹ i j *
      form (g x) (J F g w T x Y (column F w s i y)) (column F w s j y)) =
        fderivWithin ℝ (trace g T) (F.S w) x Y -
          form (g x) (J F g w T x Y (F.N g w x)) (F.N g w x) := by
  intro x
  have hz : (s,y) ∈ box 2 := ⟨hs,trivial⟩
  rw [J_trace_ambient H hT (F.mem w hz) Y]
  simp only [J_pair H]
  exact graph_trace (w := w) H hs y (covTwo (F.tensorD g w T x Y))

end Curvature.Initial.ForcedStrip.VectorTrace
