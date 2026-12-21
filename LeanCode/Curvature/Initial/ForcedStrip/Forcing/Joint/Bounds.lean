import Curvature.Initial.ForcedStrip.Forcing.Joint.Residual
import Curvature.Initial.ForcedStrip.Forcing.First.Pointwise

/-!
# Pointwise bounds for the combined flux and source terms

For `st:initial-angular:r-forcing`, the only curvature size in the
three estimates is the undifferentiated Ricci tensor. The residual
estimate uses the combined constraint on the open interior, then
extends by continuity of all the Cartesian expressions.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} (H : Datum τ CL ε g k F) (d : Direction w)

open Continuity (frame length ricciLength)
open Low (vectorSize)
open Norms (magnitude)
open VectorTrace.Elliptic (normal_length)

namespace Joint

local notation "S" => F.S w
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "R" => combined F g k w
local notation "α" => F.alpha g w
local notation "θ" => F.thetaArray g w
local notation "dk" => F.tensorDLength g w (kArray k)
local notation "R₀" => (dk x + ricciLength g x)
local notation "E₀" => etaFlux F g k w d

include H

theorem residual_closed (hx : x ∈ S) :
    |jointResidual F g k w x (W x)| ≤ 324 *
      ((magnitude g θ x + vectorSize g α x + magnitude g (kArray k) x) * dk x +
        magnitude g (kArray k) x * ricciLength g x) * vectorSize g W x := by
  let A := fun y => |jointResidual F g k w y (W y)|
  let B := fun y => 324 *
      ((magnitude g θ y + vectorSize g α y + magnitude g (kArray k) y) * dk y +
        magnitude g (kArray k) y * ricciLength g y) * vectorSize g W y
  have ha : ContinuousOn A S := (continuous_residual H
    (H.inverse.regular_W H.ambient d).smooth.continuousOn).abs
  have ht := FirstNormal.Bulk.theta_continuous H w
  have hu := LapseMultipliers.size_continuous H
    ((H.inverse.joint_alpha H.ambient).restrict w).smooth.continuousOn
  have hk := VectorTrace.magnitude_continuous H (FirstNormal.Bulk.regular_k H w)
  have hd := (First.dk_two H w).continuous
  have hr := (FirstTheta.Bounds.ricci H w).continuous
  have hw := FirstNormal.Bulk.W_continuous H d
  have hb : ContinuousOn B S :=
    (continuousOn_const.mul ((((ht.add hu).add hk).mul hd).add (hk.mul hr))).mul hw
  have he (y) (hy : y ∈ F.inside w) : A y ≤ B y :=
    residual_bound H hy (H.open_extension (F.open_inside w) Subset.rfl) (W y)
  exact min_eq_left_iff.mp
    (FirstNormal.closed_eq (ha.inf hb) ha (fun _ hy => min_eq_left (he _ hy)) hx)

theorem flux_le (hx : x ∈ S) :
    vectorSize g E₀ x ≤ R₀ * vectorSize g W x := by
  have hp := H.ambient.data.positive x
  have h₀ : 0 ≤ R₀ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rcases (show 0 ≤ length (g x) (E₀ x) from Real.sqrt_nonneg _).eq_or_lt with hz | hz
  · rw [vectorSize,← hz]
    exact mul_nonneg h₀ (Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_right _ hz
  change length (g x) (E₀ x) * length (g x) (E₀ x) ≤ _
  rw [← sq,LapseMultipliers.length_sq hp,flux_pair H d hx _ (flux_tangent H d hx)]
  exact (le_abs_self _).trans ((First.combined_le H hx _ _).trans_eq (mul_right_comm _ _ _))

theorem correction_le (hx : x ∈ S) :
    |jointCorrection F g k w d x| ≤ R₀ *
      ((3 * magnitude g θ x + vectorSize g α x) * vectorSize g W x +
        3 * F.vectorDLength g w W x) := by
  have ht := First.mean_le H w x
  have hn := First.combined_le H hx (N x) (W x)
  rw [normal_length H hx,mul_one] at hn
  have ha := First.combined_le H hx (α x) (W x)
  have h₀ : 0 ≤ R₀ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he (i : Fin 3) : |R x (frame (g x) i)
      (F.vectorD g w W x (frame (g x) i))| ≤ R₀ * F.vectorDLength g w W x := by
    have hu := First.combined_le H hx (frame (g x) i) (F.vectorD g w W x (frame (g x) i))
    have hv := FirstNormal.vector_direction_le H w W x (frame (g x) i)
    rw [First.frame_unit H,mul_one] at hu hv
    exact hu.trans (mul_le_mul_of_nonneg_left hv h₀)
  rw [jointCorrection]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..)
    (VectorTrace.Time.sum_le he)).trans ?_)
  rw [abs_mul,abs_neg]
  refine (add_le_add (add_le_add (mul_le_mul ht hn (abs_nonneg _)
    ((abs_nonneg _).trans ht)) ha) le_rfl).trans_eq ?_
  unfold vectorSize
  ring

end Joint
end Curvature.Initial.ForcedStrip.Forcing
