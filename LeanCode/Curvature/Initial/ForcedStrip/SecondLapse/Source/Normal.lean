import Curvature.Initial.ForcedStrip.SecondLapse.Source.Basic
import Curvature.Initial.ForcedStrip.Forcing.Products.Bounds

/-!
# Covariant products in the twice varied normal source

Lemma 49.25 (`st:initial-angular:second-A`). Differentiate k and
both of its arguments in each scalar. The only derivative falling
on Z is in the direction N. This is needed for use of the assumed
half-order bound on the normal derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)
open Continuity (times frame length ricciLength)
open VectorTrace (covTwo sharp)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup)
open Low (vectorSize kArray)
open VectorTrace.Elliptic (form_le covTwo_le normal_length covTwo_theta)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_continuous full_tensor regular_k)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "T" => F.T₁ w g d
local notation "T₂" => F.T₂ w g d
local notation "θ" => F.thetaArray g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "v₁" => F.v w g d
local notation "v₂" => F.secondLapse w g d
local notation "Dₙ" => F.nScalar g w
local notation "Dₓ" => fderivWithin ℝ

open FirstNormal (vector_direction_le tensor_direction_le)
open Forcing.Products (rate rate_le)
open Forcing.First (dK_le)

local notation "K" => magnitude g (kArray k)
local notation "dK" => F.tensorDLength g w (kArray k)
local notation "u" => vectorSize g W
local notation "z₀" => vectorSize g Z
local notation "dN" => F.vectorDLength g w N
local notation "dW" => F.vectorDLength g w W
local notation "dZ" => vectorSize g (F.vectorN g w Z)

include H

theorem kNW_le (hx : x ∈ F.S w) :
    |Dₓ (F.kNW g k w d) (F.S w) x (W x)| ≤
      dK x * u x * u x + K x * (dN x * u x) * u x + K x * (dW x * u x) := by
  have hp := H.ambient.data.positive x
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have he := FirstNormal.covTwo_product (regular_k H w) hn hw hx g (W x)
  change Dₓ (F.kNW g k w d) (F.S w) x (W x) = _ at he
  rw [he]
  have h₁ := covTwo_le hp (F.tensorD g w (kArray k) x (W x)) (N x) (W x)
  have h₂ := covTwo_le hp (kArray k x) (F.vectorD g w N x (W x)) (W x)
  have h₃ := covTwo_le hp (kArray k x) (N x) (F.vectorD g w W x (W x))
  rw [normal_length H hx,mul_one] at h₁ h₃
  have hz : 0 ≤ length (g x) (W x) := Real.sqrt_nonneg _
  have hk := Norms.length_nonneg (g x) (kArray k x)
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · exact h₁.trans (mul_le_mul_of_nonneg_right (tensor_direction_le H w _ x _) hz)
  · exact h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (vector_direction_le H w _ x _) hk) hz)
  · exact h₃.trans (mul_le_mul_of_nonneg_left (vector_direction_le H w _ x _) hk)

theorem kWWNZ_eq (hx : x ∈ F.S w) :
    Dₙ (F.kWWNZ g k w d) x =
      rate F g w (kArray k) W W x (F.vectorN g w W x) +
      rate F g w (kArray k) N Z x (F.vectorN g w Z x) := by
  have hk := regular_k H w
  have hn := (H.inverse.joint_N H.ambient).restrict w
  have hw := H.inverse.regular_W H.ambient d
  have hz := H.inverse.regular_Z H.ambient d
  have h₁ := (Forcing.Products.regular_tested hk hw hw).smooth.differentiableOn (by simp) _ hx
  have h₂ := (Forcing.Products.regular_tested hk hn hz).smooth.differentiableOn (by simp) _ hx
  rw [← Forcing.Products.N_tested H hx hk hw hw,← Forcing.Products.N_tested H hx hk hn hz]
  simp only [F.nScalar_eq H.ambient.data.positive]
  change Dₓ (Forcing.Products.tested (kArray k) W W +
    Forcing.Products.tested (kArray k) N Z) (F.S w) x (N x) = _
  rw [fderivWithin_add (F.unique w x hx) h₁ h₂,add_apply]

theorem kWWNZ_le (hx : x ∈ F.S w) :
    |Dₙ (F.kWWNZ g k w d) x| ≤
      dK x * u x * u x + K x * dW x * u x + K x * u x * dW x +
      (dK x * z₀ x + K x * dN x * z₀ x + K x * dZ x) := by
  have h₁ := rate_le H hx (kArray k) W W (F.vectorN g w W x)
  have h₂ := rate_le H hx (kArray k) N Z (F.vectorN g w Z x)
  rw [show vectorSize g N x = 1 from normal_length H hx,mul_one,mul_one] at h₂
  have hu : vectorSize g (F.vectorN g w W) x ≤ dW x := by
    have hh := vector_direction_le H w W x (N x)
    rwa [normal_length H hx,mul_one] at hh
  have hn : vectorSize g (F.vectorN g w N) x ≤ dN x := by
    have hh := vector_direction_le H w N x (N x)
    rwa [normal_length H hx,mul_one] at hh
  have hK : 0 ≤ K x := Norms.length_nonneg _ _
  have hw : 0 ≤ u x := Real.sqrt_nonneg _
  have hz : 0 ≤ z₀ x := Real.sqrt_nonneg _
  rw [kWWNZ_eq H d hx]
  refine (abs_add_le ..).trans (add_le_add (h₁.trans ?_) (h₂.trans ?_))
  · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu hK) hw))
      (mul_le_mul_of_nonneg_left hu (mul_nonneg hK hw))
  · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn hK) hz)) le_rfl

omit H in
private theorem collect {k l m h z y n a b c e : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (hn : 0 ≤ n)
    (ha : |a| ≤ (l + 2 * (k*n)) * z)
    (hb : |b| ≤ l*m*m + k*(n*m)*m + k*(h*m))
    (hc : |c| ≤ l*m*m + k*h*m + k*m*h + (l*z + k*n*z + k*y))
    (he : e = a + 4*b + 2*c) :
    |e| ≤ 8 * ((m^2 + z)*(l + k*n) + m*(k*h) + k*y) := by
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left hb (by norm_num)))
    (mul_le_mul_of_nonneg_left hc (by norm_num))).trans ?_
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem normalK_le (hx : x ∈ F.S w) :
    |normalK F g k w d x| ≤ 8 *
      ((u x ^ 2 + z₀ x) * (dK x + K x * dN x) + u x * (K x * dW x) + K x * dZ x) :=
  collect (Norms.length_nonneg _ _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (dK_le H hx (Z x)) (kNW_le H d hx) (kWWNZ_le H d hx) rfl

end Curvature.Initial.ForcedStrip.SecondLapse
