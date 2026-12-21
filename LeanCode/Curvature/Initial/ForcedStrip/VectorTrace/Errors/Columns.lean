import Curvature.Initial.ForcedStrip.VectorTrace.Errors.Vertical
import Curvature.Initial.ForcedStrip.VectorTrace.Errors.Symbols
import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Columns

/-!
# Graph connection coefficients in the two horizontal directions

Proposition 49.20 (`st:initial-angular:vector-trace-prop`).
Use the normal component of the ambient derivative and the vertical
column estimate. Its tangential component is the pushed leaf connection.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field)
open Continuity (frame length times)
open Low (symbols symbolLength)
open Norms (magnitude)
open Sobolev (sum_coord_axis axis classicalGradient)

namespace Errors

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    {c x : Ambient} {s : ℝ}

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (h : Fields F g w V T B c ε) (hs : s ∈ times 2)

local notation "X" => F.X w
local notation "Y" => column F w s
local notation "N" => F.N g w
local notation "Θ" => magnitude g (F.thetaArray g w)
local notation "G" => symbolLength g
local notation "Γ" => Chart.christoffel (field g)
local notation "A" => (fun x => magnitude g T x + magnitude g B x)
local notation "DB" => F.tensorPLength g w B
local notation "DG" => (fun x => ‖classicalGradient (symbols g) x‖)
local notation "err" => errorSize F g w V T B

include H hsmall hs

theorem gamma_column (i : Fin 2) (y : Plane) (u : Ambient) :
    ‖Γ (X (s,y)) (Y i y) u‖ ≤ 108 * G (X (s,y)) * ‖u‖ := by
  refine (gamma_le H _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left (column_norm H hsmall hs i y (w := w))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 27) (norm_nonneg _))).trans_eq (by unfold symbolLength; ring)

theorem gamma_columns (i j : Fin 2) (y : Plane) :
    ‖Γ (X (s,y)) (Y i y) (Y j y)‖ ≤ 432 * G (X (s,y)) := by
  refine (gamma_column H hsmall hs i y (Y j y)).trans ?_
  exact (mul_le_mul_of_nonneg_left (column_norm H hsmall hs j y (w := w))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 108) (norm_nonneg _))).trans_eq (by unfold symbolLength; ring)

theorem derivative_columns (i j : Fin 2) (y : Plane) :
    ‖fderiv ℝ (Y j) y (axis i)‖ ≤ 16000 * (G (X (s,y)) + Θ (X (s,y))) := by
  let z := X (s,y)
  let u := fderiv ℝ (Y j) y (axis i)
  let t := Γ z (Y i y) (Y j y)
  have hz : z ∈ F.S w := F.mem w ⟨hs,trivial⟩
  have he : form (g z) (N z) u = -F.theta g w z (Y i y) (Y j y) - form (g z) (N z) t := by
    rw [eq_sub_iff_add_eq,← map_add]
    exact L_normal H hs i j y
  have hh : |form (g z) (N z) t| ≤ 2 * (432 * G z) :=
    (normal_pair H hz t).trans
      (mul_le_mul_of_nonneg_left (gamma_columns H hsmall hs i j y) (by norm_num))
  refine (vertical_le H hsmall hs y u (derivative_vertical hs F w i j y)).trans ?_
  change 18 * |form (g z) (N z) u| ≤ 16000 * (G z + Θ z)
  rw [he]
  have h₁ := (abs_sub ..).trans (add_le_add
    ((abs_neg _).trans_le (theta_columns H hsmall hs i j y (w := w))) hh)
  have hG : 0 ≤ G z := norm_nonneg _
  have ht : 0 ≤ Θ z := Norms.length_nonneg _ _
  change |-F.theta g w z (Y i y) (Y j y) - form (g z) (N z) t| ≤ 4 * Θ z + _ at h₁
  linarith only [h₁,hG,ht]

theorem L_bound (i j : Fin 2) (y : Plane) :
    ‖L F g w s i j y‖ ≤ 17000 * (G (X (s,y)) + Θ (X (s,y))) := by
  unfold L
  refine (norm_add_le ..).trans ((add_le_add (derivative_columns H hsmall hs i j y)
    (gamma_columns H hsmall hs i j y)).trans ?_)
  have hg : 0 ≤ G (X (s,y)) := norm_nonneg _
  have ht : 0 ≤ Θ (X (s,y)) := Norms.length_nonneg _ _
  linarith only [hg,ht]

theorem push_connection_le (i j : Fin 2) (y : Plane) :
    ‖F.push w s y (F.leafConnection g w s y (axis i) (axis j))‖ ≤
      85000 * (G (X (s,y)) + Θ (X (s,y))) := by
  have hx : X (s,y) ∈ F.S w := F.mem w ⟨hs,trivial⟩
  rw [leafConnection_push H hs]
  exact (projection_norm H hx _).trans
    ((mul_le_mul_of_nonneg_left (L_bound H hsmall hs i j y) (by norm_num : (0:ℝ) ≤ 5)).trans_eq
      (by ring))

theorem leaf_connection_le (i j l : Fin 2) (y : Plane) :
    |F.leafConnection g w s y (axis i) (axis j) l| ≤
      85000 * (G (X (s,y)) + Θ (X (s,y))) := by
  have h₁ := push_connection_le H hsmall hs i j y (w := w)
  have h₂ := (foot_component F w _ l).trans h₁
  rwa [F.foot_push w hs] at h₂

end Errors
end Curvature.Initial.ForcedStrip.VectorTrace
