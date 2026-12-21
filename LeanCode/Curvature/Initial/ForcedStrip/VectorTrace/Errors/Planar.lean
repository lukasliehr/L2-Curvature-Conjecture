import Curvature.Initial.ForcedStrip.VectorTrace.Errors.Tangent
import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Planar

/-!
# Comparing Cartesian and covariant second derivatives

For `st:initial-angular:vector-trace-prop`, the derivative of
Γ(Xⱼ,V) includes the derivatives of all three factors. Only the
tangential Cartesian derivative of V occurs.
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

private theorem planar_arithmetic {r t d a b v : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) :
    81*d*4*4*v + 27*r*(16000*(r+t))*v + 108*r*(144*a + 108*r*v) + 108*r*(144*a) ≤
      500000 * ((d + r^2 + r*t)*v + (r+t)*a + b) := by
  linarith only [mul_nonneg hd hv,mul_nonneg (sq_nonneg r) hv,
    mul_nonneg (mul_nonneg hr ht) hv,mul_nonneg hr ha,mul_nonneg ht ha,hb]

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

theorem magnitude_sum_nonneg (g : Field) (T : Ambient → AmbientTensor 0 2)
    (B : Ambient → AmbientTensor 1 1) (x : Ambient) :
    0 ≤ magnitude g T x + magnitude g B x :=
  add_nonneg (Norms.length_nonneg _ _) (Norms.length_nonneg _ _)

include H hsmall h hs

theorem planar (i j : Fin 2) (y : Plane) :
    ‖R F w V c s i j y - secondArray F g w V s i j y‖ ≤ 500000 * err (X (s,y)) := by
  let z := X (s,y)
  have hi := column_norm H hsmall hs i y (w := w)
  have hj := column_norm H hsmall hs j y (w := w)
  have hg : 0 ≤ G z := norm_nonneg _
  have ht : 0 ≤ Θ z := Norms.length_nonneg _ _
  have ha := magnitude_sum_nonneg g T B z
  have hd : 0 ≤ DG z := norm_nonneg _
  have hb : 0 ≤ DB z := Real.sqrt_nonneg _
  have hv := norm_nonneg (V z)
  have h₁ : ‖fderiv ℝ Γ z (Y i y) (Y j y) (V z)‖ ≤ 81 * DG z * 4 * 4 * ‖V z‖ := by
    refine (gamma_derivative_le H _ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hj
        (norm_nonneg _) (by positivity)) hv
  have h₂ : ‖Γ z (fderiv ℝ (Y j) y (axis i)) (V z)‖ ≤
      27 * G z * (16000 * (G z + Θ z)) * ‖V z‖ := by
    refine (gamma_le H _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (derivative_columns H hsmall hs i j y) (by positivity)) hv
  have h₃ : ‖Γ z (Y j y) (fderivWithin ℝ V (F.S w) z (Y i y))‖ ≤
      108 * G z * (144 * A z + 108 * G z * ‖V z‖) :=
    (gamma_column H hsmall hs j y _).trans
      (mul_le_mul_of_nonneg_left (V_derivative H hsmall h hs i y) (by positivity))
  have h₄ : ‖Γ z (Y i y) (U F g w V s j y)‖ ≤ 108 * G z * (144 * A z) :=
    (gamma_column H hsmall hs i y _).trans
      (mul_le_mul_of_nonneg_left (U_bound H hsmall h hs j y) (by positivity))
  rw [norm_sub_rev,secondArray_planar H h.regular hs c,add_assoc (R F w V c s i j y),
    add_sub_cancel_left]
  refine (norm_add_le ..).trans ((add_le_add ?_ h₄).trans
    (planar_arithmetic hg ht hd ha hb hv))
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂)) h₃)

end Errors
end Curvature.Initial.ForcedStrip.VectorTrace
