import Curvature.Initial.ForcedStrip.Forcing.Products.Bounds
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Endomorphism

/-!
# The strong part of the differentiated first lapse products

For Lemma 49.16 (`st:initial-angular:r-forcing`), `P_normal` separates
the three weak products. The majorant below retains only first
derivatives of the background factors, the first derivative of the
angular tensor, and the velocity remainder. In particular neither
Nq nor the leaf differential of r occurs in the majorant.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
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
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "U" => F.vectorN g w W
local notation "Dₙ" => F.nScalar g w
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536


section
variable (F : Phase) (g k : Field) (w : Sphere) (d : Direction w) (x : Ambient)

def strongCost :=
  let V := F.W w g d
  let P₀ := F.dP g w (F.a g w)
  let t := magnitude g (F.thetaArray g w) x
  let D := magnitude g (F.T₁ w g d) x
  let K := magnitude g (kArray k) x
  let b := vectorSize g P₀ x
  let z := vectorSize g (F.alpha g w) x
  let M := vectorSize g V x
  let u := vectorSize g (F.vectorN g w V) x
  let db := vectorSize g (F.vectorN g w P₀) x
  let dz := vectorSize g (F.vectorN g w (F.alpha g w)) x
  let dt := F.tensorDLength g w (F.thetaArray g w) x
  let dD := F.tensorDLength g w (F.T₁ w g d) x
  let dK := F.tensorDLength g w (kArray k) x
  let R := vectorSize g (remainder F g w d) x
  Products.cost (M * b) (t * M * b) (3 * D) |F.q g w x| (3 * t)
    (u * b + M * db) (dt * M * b + t * u * b + t * M * db)
    (3 * dD) (3 * dt) (3 * (dt * D) + 3 * (t * dD))
    (dK * z * M + K * dz * M + K * z * u)
    (dK * u + K * z * u + K * R)

end

include H

/-- The derivative of α in the strong term uses only the derivative
of p and the product of q with p. -/
theorem normal_alpha_le (hx : x ∈ F.S w) (ha : 1/2 ≤ a x) :
    vectorSize g (F.vectorN g w α) x ≤
      2 * vectorSize g (F.vectorN g w p) x + 4 * |q x| * vectorSize g p x := by
  have hp := H.ambient.data.positive x
  have he := congrArg (length (g x)) (FirstNormal.alpha_product H hx (N x))
  rw [LapseMultipliers.length_smul hp,abs_of_pos (H.inverse.a_pos H.ambient.data.positive w hx)] at he
  have hu := (mul_le_mul_of_nonneg_right ha (show 0 ≤
    length (g x) (F.vectorD g w α x (N x)) from Real.sqrt_nonneg _)).trans
      (he.trans_le (FirstNormal.length_sub hp ..))
  rw [FirstNormal.length_neg hp,LapseMultipliers.length_smul hp,
    ← F.nScalar_eq H.ambient.data.positive] at hu
  have hb := hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (FirstNormal.alpha_le H hx ha) (abs_nonneg _)))
  change (1/2 : ℝ) * vectorSize g (F.vectorN g w α) x ≤
    vectorSize g (F.vectorN g w p) x + |q x| * (2 * vectorSize g p x) at hb
  linarith only [hb]

theorem Pstrong_le (hx : x ∈ F.inside w) (ha : 1/2 ≤ a x) :
    |Pstrong F g k w d x| ≤ strongCost F g k w d x := by
  have hp := H.ambient.data.positive x
  have hi : |(a x)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (H.inverse.a_pos H.ambient.data.positive w hx.1))]
    exact FirstNormal.inv_bound ha
  have hi' : |-((a x)⁻¹)^2 * q x| ≤ 4 * |q x| := by
    rw [abs_mul,abs_neg,abs_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (abs_nonneg _) hi 2).trans_eq (by norm_num)) (abs_nonneg _)
  have ht : |F.H₁ w g d x| ≤ 3 * magnitude g T x := by
    rw [← Products.trace_first H d hx]
    exact Products.tr_le hp _
  have hm : |F.H g w x| ≤ 3 * magnitude g θ x := by
    rw [← Products.trace_theta]
    exact Products.tr_le hp _
  have hh := (abs_add_le ..).trans (add_le_add (form_le hp (U x) (p x))
    (form_le hp (W x) (F.vectorN g w p x)))
  have he := Products.rate_le H hx.1 (kArray k) N U (remainder F g w d x)
  rw [show vectorSize g N x = 1 from normal_length H hx.1,mul_one,mul_one] at he
  exact Products.cost_bound hi hi' (form_le hp (W x) (p x))
    (covTwo_le hp (θ x) (W x) (p x)) ht hm hh
    (Products.rate_le H hx.1 θ W p (F.vectorN g w p x))
    (Products.normal_tr_le H hx.1 T) (Products.normal_tr_le H hx.1 θ)
    (Products.normal_pair_le H hx.1 θ T)
    (Products.rate_le H hx.1 (kArray k) α W (U x)) he

end Curvature.Initial.ForcedStrip.Forcing
