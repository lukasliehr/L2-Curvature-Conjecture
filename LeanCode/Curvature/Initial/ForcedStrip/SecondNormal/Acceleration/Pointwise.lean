import Curvature.Initial.ForcedStrip.SecondNormal.Acceleration.Identity

/-!
# Pointwise derivative estimates for the acceleration

Lemma 49.26 (`st:initial-angular:Z-bounds`), part 1. In the product
identity for the acceleration variation, the projected gradient of
v is differentiated only in tangential directions. All multiplier
factors keep their actual vector lengths.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Acceleration
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace.Elliptic (form_le shape_le scalar_tangent_le vectorD_length_le normal_length leaf_length)
open Low (vectorSize)
open Norms (magnitude)
open Continuity (length)
open Forcing (h)
open FirstNormal (length_add length_sub vector_leaf_le)
open LapseMultipliers (length_smul)

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient} (hx : x ∈ F.S w)
    (ha : 1/2 ≤ F.a g w x)

local notation "a" => F.a g w
local notation "p" => F.dP g w a
local notation "q" => F.q g w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "v" => F.v w g d
local notation "t" => F.dP g w v
local notation "α" => F.alpha g w
local notation "β" => F.δα w g d 1
local notation "b" => h F g w d
local notation "S" => F.S w
local notation "e" => F.leafFrame g w x
local notation "D" => F.vectorD g w
local notation "full" => F.vectorDLength g w
local notation "tan" => F.vectorPLength g w
local notation "m" => vectorSize g
local notation "ℓ" => length (g x)
local notation "∂ₓ" => fderivWithin ℝ

include H hx

theorem delta_le :
    m β x ≤ m (F.vectorN g w W) x + magnitude g (F.thetaArray g w) x * m W x := by
  rw [vectorSize,variation_eq H d hx]
  exact (length_add (H.ambient.data.positive x) ..).trans
    (add_le_add le_rfl (shape_le H _ _))

theorem h_slope (i : Fin 2) :
    |∂ₓ b S x (e i)| ≤ full W x * m p x + m W x * full p x := by
  have hp := H.ambient.data.positive x
  rw [pairing H d hx]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · exact (form_le hp _ _).trans
      (mul_le_mul_of_nonneg_right (vector_leaf_le H hx W i) (Real.sqrt_nonneg _))
  · exact (form_le hp _ _).trans
      (mul_le_mul_of_nonneg_left (vector_leaf_le H hx p i) (Real.sqrt_nonneg _))

theorem slope (i : Fin 2) (f : Ambient → ℝ) :
    |∂ₓ f S x (e i)| ≤ m (F.dP g w f) x := by
  have ht := scalar_tangent_le H hx _ (F.frame_du w g H.inverse hx i) f
  rwa [leaf_length H hx,mul_one] at ht

theorem tangent (i : Fin 2) (V : Ambient → Ambient) : ℓ (D V x (e i)) ≤ tan V x := by
  have ht := vectorD_length_le H hx _ (F.frame_du w g H.inverse hx i) V
  rwa [leaf_length H hx,mul_one] at ht

include ha

theorem alpha_point :
    tan α x ≤ 2 * (2 * full p x + 4 * (m p x)^2) := by
  have he := FirstNormal.vectorD_alpha_le H hx ha
  exact FirstNormal.sum_two ((Real.sqrt_nonneg _).trans (he 0)) (fun _ => Real.sqrt_nonneg _) he

theorem delta_point :
    tan β x ≤ 4 * (
      ((m (F.dP g w q) x * m W x + |q x| * full W x) +
        ((full W x * m p x + m W x * full p x) + (m W x * m p x) * full N x)) +
      (m p x * m β x + (m t x * m α x + |v x| * tan α x) + tan t x)) := by
  let R := ((m (F.dP g w q) x * m W x + |q x| * full W x) +
    ((full W x * m p x + m W x * full p x) + (m W x * m p x) * full N x)) +
    (m p x * m β x + (m t x * m α x + |v x| * tan α x) + tan t x)
  have hp := H.ambient.data.positive x
  have h₀ (i : Fin 2) : ℓ (a x • D β x (e i)) ≤ R := by
    rw [derivative H d hx]
    refine (length_sub hp ..).trans (add_le_add
      ((length_add hp ..).trans (add_le_add ((length_add hp ..).trans (add_le_add ?_ ?_))
        ((length_add hp ..).trans (add_le_add ?_ ?_))))
      ((length_add hp ..).trans (add_le_add
        ((length_add hp ..).trans (add_le_add ?_ ((length_add hp ..).trans (add_le_add ?_ ?_))))
        (tangent H hx i t))))
    · rw [length_smul hp]
      exact mul_le_mul_of_nonneg_right (slope H hx i q) (Real.sqrt_nonneg _)
    · rw [length_smul hp]
      exact mul_le_mul_of_nonneg_left (vector_leaf_le H hx W i) (abs_nonneg _)
    · rw [length_smul hp,normal_length H hx,mul_one]
      exact h_slope H d hx i
    · rw [length_smul hp]
      exact mul_le_mul (form_le hp _ _) (vector_leaf_le H hx N i) (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · rw [length_smul hp]
      exact mul_le_mul_of_nonneg_right (slope H hx i a) (Real.sqrt_nonneg _)
    · rw [length_smul hp]
      exact mul_le_mul_of_nonneg_right (slope H hx i v) (Real.sqrt_nonneg _)
    · rw [length_smul hp]
      exact mul_le_mul_of_nonneg_left (tangent H hx i α) (abs_nonneg _)
  have hh (i : Fin 2) : ℓ (D β x (e i)) ≤ 2 * R := by
    have hh := h₀ i
    rw [length_smul hp,abs_of_pos (H.inverse.a_pos H.ambient.data.positive w hx)] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right ha (show 0 ≤ ℓ (D β x (e i)) from Real.sqrt_nonneg _)]
  exact (FirstNormal.sum_two ((Real.sqrt_nonneg _).trans (hh 0))
    (fun _ => Real.sqrt_nonneg _) hh).trans_eq (by change 2 * (2*R) = 4*R; ring)

end Curvature.Initial.ForcedStrip.SecondNormal.Acceleration
