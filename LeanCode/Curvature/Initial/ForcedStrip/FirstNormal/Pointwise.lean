import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Contractions
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Endomorphism

/-!
# Pointwise inputs for the first angular normal estimate

Lemma 49.22 (`st:initial-angular:W-bounds`). Combine the two rank-one
terms in the derivative of B. Together with `dh_le`, `dm_le` and
`fields`, this controls the geometric inputs of the graph estimate
on the entire closed strip.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open Sobolev (sum_coord_axis axis)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize kArray)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "v₁" => F.v w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "α" => F.alpha g w
local notation "p" => F.dP g w (F.a g w)
local notation "L" => F.leafFrame g w
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


include H in
theorem dB_le (hx : x ∈ F.S w) (ha : 1/2 ≤ a x) :
    F.tensorPLength g w (B F g w d) x ≤
      2 * (2 * vectorSize g p x * F.vectorDLength g w W x +
        vectorSize g W x * (2 * F.vectorDLength g w p x + 4 * vectorSize g p x ^ 2)) := by
  have hp := H.ambient.data.positive x
  have hn : 0 ≤ vectorSize g p x := Real.sqrt_nonneg _
  have hw : 0 ≤ vectorSize g W x := Real.sqrt_nonneg _
  have hd : 0 ≤ F.vectorDLength g w W x := Real.sqrt_nonneg _
  have hu : 0 ≤ F.vectorDLength g w p x := Real.sqrt_nonneg _
  refine sum_two (by positivity) (fun _ => Norms.length_nonneg _ _) fun i => ?_
  rw [B_derivative H d hx]
  refine (tensor_triangle ..).trans ?_
  rw [outer_length hp,outer_length hp,mul_comm _ (length (g x) (W x))]
  exact add_le_add
    (mul_le_mul (alpha_le H hx ha) (vector_leaf_le H hx W i) (Real.sqrt_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (vectorD_alpha_le H hx ha i) hw)

end Curvature.Initial.ForcedStrip.FirstNormal
