import Curvature.Initial.ForcedStrip.VectorTrace.Errors.Planar
import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Second
import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Product

/-!
# Pointwise errors relative to the same planar Hessian

In `st:initial-angular:vector-trace-prop`, subtract the same covariant
second derivative array in both comparisons. The derivative of B enters
only in the comparison with J. The constants are numerical and uniform
in the level, direction and datum.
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

namespace Errors

private theorem geometric_arithmetic {r t d a b v : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) :
    288*b + 36*a*(17000*(r+t)) ≤ 3500000 * ((d + r^2 + r*t)*v + (r+t)*a + b) ∧
    36*a*(85000*(r+t)) ≤ 3500000 * ((d + r^2 + r*t)*v + (r+t)*a + b) := by
  constructor <;> linarith only [mul_nonneg hd hv,mul_nonneg (sq_nonneg r) hv,
    mul_nonneg (mul_nonneg hr ht) hv,mul_nonneg hr ha,mul_nonneg ht ha,hb]

private theorem geometric_bounds (x : Ambient) :
    288 * DB x + 36 * A x * (17000 * (G x + Θ x)) ≤ 3500000 * err x ∧
      36 * A x * (85000 * (G x + Θ x)) ≤ 3500000 * err x :=
  geometric_arithmetic (norm_nonneg _) (Norms.length_nonneg _ _) (norm_nonneg _)
    (magnitude_sum_nonneg g T B x) (Real.sqrt_nonneg _) (norm_nonneg _)

include H hsmall h hs

theorem tensor (i j : Fin 2) (y : Plane) :
    ‖secondArray F g w V s i j y - J F g w T (X (s,y)) (Y i y) (Y j y)‖ ≤
      3500000 * err (X (s,y)) := by
  let z := X (s,y)
  let u := L F g w s i j y
  have ha := magnitude_sum_nonneg g T B z
  have ht := (tensor_action H T B z u).trans
    (mul_le_mul_of_nonneg_left (L_bound H hsmall hs i j y) (mul_nonneg (by norm_num) ha))
  have hd := tensorD_B_bound H hsmall hs B i j y (w := w)
  rw [secondArray_tensor H h hs]
  simp only [add_assoc,add_sub_cancel_left]
  exact (norm_add_le ..).trans ((add_le_add hd ht).trans (geometric_bounds z).1)

theorem intrinsic (i j : Fin 2) (y : Plane) :
    ‖secondArray F g w V s i j y - F.vectorPP g w V (X (s,y)) (Y i y) (Y j y)‖ ≤
      3500000 * err (X (s,y)) := by
  let z := X (s,y)
  have hz : z ∈ F.S w := F.mem w ⟨hs,trivial⟩
  have ha := magnitude_sum_nonneg g T B z
  rw [secondArray_intrinsic H h.regular hs,add_sub_cancel_left]
  exact (vectorD_bound H h hz _ (F.push_du w H.inverse hs y _)).trans
    ((mul_le_mul_of_nonneg_left (push_connection_le H hsmall hs i j y)
      (mul_nonneg (by norm_num) ha)).trans (geometric_bounds z).2)

end Errors

include H hsmall h hs in
/-- Both errors needed for the graph trace, including the two end levels. -/
theorem R_errors (i j : Fin 2) (y : Plane) :
    ‖R F w V c s i j y - J F g w T (X (s,y)) (Y i y) (Y j y)‖ ≤
      4000000 * err (X (s,y)) ∧
    ‖R F w V c s i j y - F.vectorPP g w V (X (s,y)) (Y i y) (Y j y)‖ ≤
      4000000 * err (X (s,y)) := by
  have hp := Errors.planar H hsmall h hs i j y
  have hh (u : Ambient)
      (hu : ‖secondArray F g w V s i j y - u‖ ≤ 3500000 * err (X (s,y))) :
      ‖R F w V c s i j y - u‖ ≤ 4000000 * err (X (s,y)) := by
    rw [← dist_eq_norm] at hp hu ⊢
    exact (dist_triangle ..).trans ((add_le_add hp hu).trans_eq (by ring))
  exact ⟨hh _ (Errors.tensor H hsmall h hs i j y),hh _ (Errors.intrinsic H hsmall h hs i j y)⟩

end Curvature.Initial.ForcedStrip.VectorTrace
