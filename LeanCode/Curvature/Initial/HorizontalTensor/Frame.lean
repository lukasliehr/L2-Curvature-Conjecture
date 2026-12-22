import Curvature.Initial.HorizontalTensor.Length
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm

/-!
# Changing the two derivative directions on a single graph

The chart differential and the orthonormal frame are evaluated
at the same point. Only the slope bound on this slice enters.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalTensor
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open ForcedStrip
open ForcedStrip (Phase Types Slot AmbientTensor)
open ForcedStrip.Norms (Horizontal Represents size leafLp)
open ForcedStrip.Leaf (ComplexField Columns part combined pull tensorSize lpRow SmoothRow
  MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow FirstOrderGraph Completed)
open HorizontalCalculus (LeafData symbols)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

open Sobolev (sum_coord_axis)
open Continuity (length)

def frameCoord (g : Field) (F : Phase) (w : Sphere) (s : ℝ) (y : Plane) (i : Fin 2) :=
  euclideanOperator (Phase.orthogonalizer (F.gamma g w s y)) (axis i)

include h

theorem gamma (y v : Plane) :
    1/2 * ‖v‖^2 ≤ form (F.gamma g w s y) v v ∧
      form (F.gamma g w s y) v v ≤ 4 * ‖v‖^2 := by
  have he (z) : ‖fderiv ℝ (fun x => F.f w (s,x)) z‖ ≤ 1 := by
    rw [← EntireGraph.norm_gradient,← F.slope_eq w h.time]
    exact h.slope z
  simpa only [EntireGraph.M,one_pow,show (2:ℝ)*(1+1)=4 by norm_num] using
    EntireGraph.induced_bounds (F.orthogonal w) h.elliptic he y v

theorem push_norm (y v : Plane) : ‖F.push w s y v‖ ≤ 3 * ‖v‖ := by
  have hh := (h.elliptic (F.X w (s,y)) (F.push w s y v)).1
  rw [F.push_pair w g h.time] at hh
  nlinarith [norm_nonneg v,norm_nonneg (F.push w s y v),(gamma h y v).2]

theorem frame_apply (y : Plane) (i : Fin 2) :
    F.leafFrame g w (F.X w (s,y)) i = F.push w s y (frameCoord g F w s y i) := by
  rw [Phase.leafFrame,F.u_X w (show (s,y) ∈ box 2 from ⟨h.time,trivial⟩),F.foot_X]
  rfl

theorem frame_coord_norm (y : Plane) (i : Fin 2) : ‖frameCoord g F w s y i‖ ≤ 2 := by
  have hh := (gamma h y (frameCoord g F w s y i)).1
  have hx := F.mem w (show (s,y) ∈ box 2 from ⟨h.time,trivial⟩)
  rw [← F.push_pair w g h.time,← frame_apply h,F.frame_pair h.metric w hx,if_pos rfl] at hh
  nlinarith

theorem push_frame (y : Plane) (i : Fin 2) :
    ∃ c : Plane, (∀ j, |c j| ≤ 2) ∧
      F.push w s y (axis i) = ∑ j, c j • F.leafFrame g w (F.X w (s,y)) j := by
  obtain ⟨v,hv⟩ := F.frame_spans h.metric w h.time y (axis i)
  let x := F.X w (s,y)
  let e := F.leafFrame g w x
  have hx := F.mem w (show (s,y) ∈ box 2 from ⟨h.time,trivial⟩)
  have he (j) : v j = form (g x) (F.push w s y (axis i)) (e j) := by
    rw [hv,map_sum,sum_apply]
    simp only [map_smul,smul_apply,smul_eq_mul,e,x,F.frame_pair h.metric w hx,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hu : length (g x) (F.push w s y (axis i)) ≤ 2 := by
    rw [length,F.push_pair w g h.time,Real.sqrt_le_iff]
    exact ⟨by norm_num,((gamma h y _).2.trans (by simp; norm_num))⟩
  have hw (j) : length (g x) (e j) = 1 := by
    rw [length,F.frame_pair h.metric w hx,if_pos rfl,Real.sqrt_one]
  refine ⟨v,fun j => ?_,hv⟩
  rw [he]
  exact (VectorTrace.Elliptic.form_le (h.metric x) _ _).trans (by rw [hw,mul_one]; exact hu)

end Curvature.Initial.HorizontalTensor
