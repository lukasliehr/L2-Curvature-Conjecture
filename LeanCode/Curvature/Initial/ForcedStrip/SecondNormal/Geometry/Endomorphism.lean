import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Products
import Curvature.Initial.ForcedStrip.SecondNormal.Geometry.Outer

/-!
# Endomorphism in the second normal graph estimate

Lemma 49.26 (`st:initial-angular:Z-bounds`). Bound the correction
and its tangential derivative by the four factor lengths. In
particular the derivative of the first acceleration variation
is tangential in its derivative slot.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (frame length)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open FirstNormal (outer outer_apply outer_length closed_eq)

set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

open FirstNormal (tensor_triangle sum_two vector_leaf_le)

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "v₂" => F.secondLapse w g d
local notation "D" => F.T₁ w g d
local notation "T" => F.T₂ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "α₁" => F.δα w g d 1
local notation "α₂" => F.δα w g d 2
local notation "L" => F.leafFrame g w
local notation "m" => normalForm F g w T
local notation "β" => B F g w d

local notation "u" => vectorSize g W
local notation "z₀" => vectorSize g Z
local notation "dZ" => F.vectorPLength g w Z
local notation "dW" => F.vectorDLength g w W
local notation "b₀" => vectorSize g α
local notation "b₁" => vectorSize g α₁
local notation "db₀" => F.vectorPLength g w α
local notation "db₁" => F.vectorPLength g w α₁

include H

theorem B_le (x : Ambient) :
    magnitude g β x ≤ b₀ x * z₀ x + 2 * (b₁ x * u x) := by
  have hp := H.ambient.data.positive x
  rw [magnitude,B]
  refine (tensor_triangle ..).trans ((add_le_add le_rfl (tensor_triangle ..)).trans_eq ?_)
  rw [outer_length hp,outer_length hp,two_mul]
  rfl

theorem dB_le (hx : x ∈ S) :
    F.tensorPLength g w β x ≤
      2 * (b₀ x * dZ x + db₀ x * z₀ x + 2 * (b₁ x * dW x + db₁ x * u x)) := by
  have ha := (H.inverse.joint_alpha H.ambient).restrict w
  have hb := regular_alpha H d 1
  have hz := H.inverse.regular_Z H.ambient d
  have hw := H.inverse.regular_W H.ambient d
  let A := rankOne g Z α
  let E := rankOne g W α₁
  have hA : Regular S A := regular_outer H hz ha
  have hE : Regular S E := regular_outer H hw hb
  have hEE : Regular S (E+E) := hE.post (φ := fun z => z+z) (contDiff_id.add contDiff_id)
  have he : β = A + (E+E) := rfl
  have hi : 0 ≤ b₀ x * dZ x + db₀ x * z₀ x + 2 * (b₁ x * dW x + db₁ x * u x) := by
    unfold vectorSize length Phase.vectorPLength Phase.vectorDLength
    positivity
  refine sum_two hi (fun _ => Norms.length_nonneg _ _) fun i => ?_
  have h₁ : Norms.length (g x) (F.tensorD g w A x (L x i)) ≤ b₀ x * dZ x + db₀ x * z₀ x :=
    (rankOne_derivative_le H hz ha hx _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (projected_column_le H hx Z i) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (projected_column_le H hx α i) (Real.sqrt_nonneg _)))
  have h₂ : Norms.length (g x) (F.tensorD g w E x (L x i)) ≤ b₁ x * dW x + db₁ x * u x :=
    (rankOne_derivative_le H hw hb hx _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (vector_leaf_le H hx W i) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (projected_column_le H hx α₁ i) (Real.sqrt_nonneg _)))
  rw [he,tensorD_add hA hEE hx,tensorD_add hE hE hx,two_mul]
  exact (tensor_triangle ..).trans (add_le_add h₁ ((tensor_triangle ..).trans (add_le_add h₂ h₂)))

end Curvature.Initial.ForcedStrip.SecondNormal
