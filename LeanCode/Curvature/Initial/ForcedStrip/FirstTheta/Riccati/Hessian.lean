import Curvature.Initial.ForcedStrip.FirstTheta.Riccati.Norm
import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Hessian

/-!
# The lapse Hessian term in the Riccati variation

Lemma 49.23 (`st:initial-angular:first-T`). In each error with one
moving input there remains a tangential slot. Symmetry places that
slot in the derivative direction. No normal-normal derivative of
the lapse is estimated.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta.Riccati
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo)
open VectorTrace.Elliptic (covTwo_theta covTwo_le vectorD_length_le form_le)
open Low (vectorSize)
open Norms (magnitude)
open Continuity (length)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient} (hx : x ∈ F.inside w)
    {X Y : Ambient} (hX : F.du w x X = 0) (hY : F.du w x Y = 0)
    (hu : length (g x) X = 1) (hz : length (g x) Y = 1)
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "W" => F.W w g d
local notation "M" => vectorSize g W x
local notation "θ" => F.thetaArray g w
local notation "T" => F.T₁ w g d
local notation "δ" => velocity F g w d x
local notation "G" => F.gradScalar g w a
local notation "D" => F.vectorPLength g w G x

include H hx

omit hx in
theorem gradient_le :
    |fderivWithin ℝ a (F.S w) x (W x)| ≤ M * vectorSize g G x := by
  rw [← F.scalar_musical H.ambient.data.positive, RicciCoordinates.form_symm
    (H.ambient.data.metric_symm x)]
  exact form_le (H.ambient.data.positive x) _ _

include hu hz

omit hx in
theorem theta_le : |F.theta g w x X Y| ≤ magnitude g θ x := by
  have hh := covTwo_le (H.ambient.data.positive x) (θ x) X Y
  rw [covTwo_theta,hu,hz,mul_one,mul_one] at hh
  exact hh

include hX in
theorem moving_input_le : |F.hessian g w a x X (δ Y)| ≤ D * M := by
  rw [Phase.hessian_apply]
  have hg := vectorD_length_le H hx.1 X hX G
  rw [hu,mul_one] at hg
  exact (form_le (H.ambient.data.positive x) _ _).trans
    (mul_le_mul hg (velocity_le H d hx hz) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

include hX hY

theorem hessianVariation_le :
    |hessianVariation F g w d x X Y| ≤
      F.hessianLength g w v x + D * M + D * M +
        (M * vectorSize g G x * magnitude g θ x + |F.q g w x| * magnitude g T x) := by
  have ha := ((H.inverse.joint_a H.ambient).restrict w).smooth.mono
    (show F.inside w ⊆ F.S w from fun _ hy => hy.1)
  have hv := hessianP_le H (H.inverse.regular_v H.ambient d) hx.1 X Y
  have ht := covTwo_le (H.ambient.data.positive x) (T x) X Y
  rw [hu,hz,mul_one,mul_one] at hv ht
  rw [hessianVariation,H.hessian_symm_inside hx ha (δ X) Y]
  refine (abs_sub ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add hv (moving_input_le H d hx hY hz hu))) (moving_input_le H d hx hX hu hz)))
    ((abs_add_le ..).trans ?_))
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (gradient_le H d) (theta_le H hu hz) (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    (mul_le_mul_of_nonneg_left ht (abs_nonneg _))

theorem weighted_le (ha : 1/2 ≤ a x) :
    |(-(a x)⁻¹ ^ 2 * v x) * F.hessianP g w a x X Y +
        (a x)⁻¹ * hessianVariation F g w d x X Y| ≤
      4 * |v x| * F.hessianLength g w a x +
      2 * (F.hessianLength g w v x + D * M + D * M +
        (M * vectorSize g G x * magnitude g θ x + |F.q g w x| * magnitude g T x)) := by
  have hi := FirstNormal.inv_bound ha
  have hp := inv_pos.mpr (H.inverse.a_pos H.ambient.data.positive w hx.1)
  have hi' : (a x)⁻¹ ^ 2 ≤ 4 := (pow_le_pow_left₀ hp.le hi 2).trans_eq (by norm_num)
  have hh := hessianP_le H ((H.inverse.joint_a H.ambient).restrict w) hx.1 X Y
  rw [hu,hz,mul_one,mul_one] at hh
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos hp]
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hi' (abs_nonneg _)) hh
    (abs_nonneg _) (by positivity))
      (mul_le_mul hi (hessianVariation_le H d hx hX hY hu hz) (abs_nonneg _) (by norm_num))

end Curvature.Initial.ForcedStrip.FirstTheta.Riccati
