import Curvature.Initial.ForcedStrip.VectorTrace.Endomorphism
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Derivative
import Curvature.Initial.ForcedStrip.VectorTrace.Errors.Columns

/-!
# Tangential derivatives of the vector and the endomorphism

For Proposition 49.20 (`st:initial-angular:vector-trace-prop`), use
the first-order equation directly on the tangent plane. Subtract the
ambient connection to recover the Cartesian derivative in the same
direction.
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
open Elliptic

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

include H

theorem sharp_norm (x : Ambient) (T : Ambient → AmbientTensor 0 2) (u : Ambient) :
    ‖sharp (g x) (T x) u‖ ≤ 4 * magnitude g T x * ‖u‖ := by
  refine (norm_le_length H.ambient x _).trans ?_
  have h₁ := (sharp_le (H.ambient.data.positive x) (T x) u).trans
    (mul_le_mul_of_nonneg_left (length_le_norm H.ambient x u) (Norms.length_nonneg _ _))
  exact (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold magnitude; ring)

theorem tensor_action (T : Ambient → AmbientTensor 0 2) (B : Ambient → AmbientTensor 1 1)
    (x u : Ambient) :
    ‖sharp (g x) (T x) u + endo (B x) u‖ ≤
      36 * (magnitude g T x + magnitude g B x) * ‖u‖ := by
  refine (norm_add_le ..).trans ((add_le_add (sharp_norm H x T u)
    (endo_le H.ambient x (B x) u)).trans ?_)
  unfold magnitude
  linarith only [mul_nonneg (Norms.length_nonneg (g x) (T x)) (norm_nonneg u)]

include h in
theorem vectorD_bound (hx : x ∈ F.S w) (u : Ambient) (hu : F.du w x u = 0) :
    ‖F.vectorD g w V x u‖ ≤ 36 * A x * ‖u‖ := by
  rw [h.tangent x hx u hu]
  exact tensor_action H T B x u

include hs hsmall

theorem tensorD_B_bound (B : Ambient → AmbientTensor 1 1) (i j : Fin 2) (y : Plane) :
    ‖endo (F.tensorD g w B (X (s,y)) (Y i y)) (Y j y)‖ ≤
      288 * F.tensorPLength g w B (X (s,y)) := by
  let z := X (s,y)
  have hz : z ∈ F.S w := F.mem w ⟨hs,trivial⟩
  have hh := (tensorD_length_le H hz (Y i y) (column_tangent H.inverse hs i y) B).trans
    (mul_le_mul_of_nonneg_left (column_length H hsmall hs y i (w := w)) (Real.sqrt_nonneg _))
  refine (endo_le H.ambient z _ _).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 36))
    (column_norm H hsmall hs j y (w := w)) (norm_nonneg _)
    (mul_nonneg (by norm_num) ((Norms.length_nonneg _ _).trans hh))).trans_eq (by ring)

include h

theorem U_bound (i : Fin 2) (y : Plane) : ‖U F g w V s i y‖ ≤ 144 * A (X (s,y)) := by
  have hx : X (s,y) ∈ F.S w := F.mem w ⟨hs,trivial⟩
  have ha : 0 ≤ A (X (s,y)) := add_nonneg (Norms.length_nonneg _ _) (Norms.length_nonneg _ _)
  exact (vectorD_bound H h hx _ (column_tangent H.inverse hs i y)).trans
    ((mul_le_mul_of_nonneg_left (column_norm H hsmall hs i y (w := w))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 36) ha)).trans_eq (by ring))

theorem V_derivative (i : Fin 2) (y : Plane) :
    ‖fderivWithin ℝ V (F.S w) (X (s,y)) (Y i y)‖ ≤
      144 * A (X (s,y)) + 108 * G (X (s,y)) * ‖V (X (s,y))‖ := by
  have hh := U_bound H hsmall h hs i y
  rw [U,Phase.vectorD] at hh
  have ha (u t : Ambient) : ‖u‖ ≤ ‖u+t‖ + ‖t‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (u+t) t
  exact (ha _ _).trans (add_le_add hh (gamma_column H hsmall hs i y (V (X (s,y)))))

end Errors
end Curvature.Initial.ForcedStrip.VectorTrace
