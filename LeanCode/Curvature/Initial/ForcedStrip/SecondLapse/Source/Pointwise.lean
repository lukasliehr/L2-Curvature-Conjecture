import Curvature.Initial.ForcedStrip.SecondLapse.Source.Normal
import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Basic

/-!
# Metric products in the second source

Lemma 49.25 (`st:initial-angular:second-A`). Separate the square of
the first angular tensor from the pairing with its second variation.
The curvature has only undifferentiated arguments.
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
local notation "a" => F.a g w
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

def normalFactor (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  vectorSize g (F.W w g d) x ^ 2 + vectorSize g (F.Z w g d) x

include H

theorem normalFactor_continuous : ContinuousOn (normalFactor F g w d) (F.S w) :=
  ((W_continuous H d).pow 2).add
    (LapseMultipliers.size_continuous H (H.inverse.regular_Z H.ambient d).smooth.continuousOn)

theorem square_le (x : Ambient) :
    |square F g w d x| ≤ 6 * (magnitude g T x ^ 2) := by
  rw [square,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (Forcing.Products.pair_le (H.ambient.data.positive x) _ _)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold magnitude; ring)

theorem interaction_le (x : Ambient) :
    |interaction F g w d x| ≤ 6 * (magnitude g θ x * magnitude g T₂ x) := by
  rw [interaction,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (Forcing.Products.pair_le (H.ambient.data.positive x) _ _)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold magnitude; ring)

theorem curvature_le (hx : x ∈ F.S w) :
    |curvature F g w d x| ≤ 2 * (normalFactor F g w d x * ricciLength g x) := by
  have hw := Forcing.First.ricci_le H x (W x) (W x)
  have hz := Forcing.First.ricci_le H x (N x) (Z x)
  rw [normal_length H hx,mul_one] at hz
  unfold curvature
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num))
    (mul_le_mul_of_nonneg_left hz (by norm_num))).trans_eq
      (by unfold normalFactor vectorSize; ring)

omit H in
theorem normalFactor_sup {C₁ M : ℝ} {d : Direction w} (hfirst : First.Output F g w d ε C₁)
    (hM : Size F g w d M) :
    stripSup F w (normalFactor F g w d) ≤ (ENNReal.ofReal C₁ ^ 2 + 1) * ENNReal.ofReal M := by
  have hw : stripSup F w (vectorSize g (F.W w g d)) ≤ ENNReal.ofReal C₁ := hfirst.normal
  refine iSup₂_le fun y hy => ?_
  unfold normalFactor
  refine (enorm_add_le ..).trans ?_
  rw [enorm_pow,add_mul,one_mul]
  exact add_le_add ((pow_le_pow_left₀ zero_le ((le_iSup₂_of_le y hy le_rfl).trans hw) 2).trans
    (le_mul_of_one_le_right zero_le hM.one)) ((le_iSup₂_of_le y hy le_rfl).trans hM.normal)

end Curvature.Initial.ForcedStrip.SecondLapse
