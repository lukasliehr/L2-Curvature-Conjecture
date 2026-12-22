import Curvature.Initial.ForcedStrip.SecondNormal.Half.Projection
import Curvature.Initial.ForcedStrip.SecondNormal.Half.Lapse
import Curvature.Initial.ForcedStrip.SecondNormal.Half.Square

/-!
# The angular acceleration at mixed order one half

Lemma 49.26 (`st:initial-angular:Z-bounds`). Apply the reciprocal
powers directly on the three Cartesian components. Both insertions
of v in v²p use the same coefficient bound. Only wp requires a
mixed norm of the coefficient.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Half

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open VectorTrace (covTwo sharp regular_prod)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup timeLp timeMeasure
  mixedComponents componentsH components leafH)
open Low (vectorSize)
open Phase (coordinate)
open LapseMultipliers (reciprocal coefficientField)
open FirstNormal.Half (sizeV multV regular_smul measurable_sizeV)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)
    {s : ℝ} {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "v₁" => F.v w g d
local notation "v₂" => F.secondLapse w g d
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "K" => ENNReal.ofReal (First.constant CL)
local notation "R" => ENNReal.ofReal (LapseMultipliers.constant CL)
local notation "δ" => ENNReal.ofReal ε
local notation "A" => F.A₂ w g d
local notation "L" => (1 + F.Z₂ w g d)
local notation "b" => (F.A₂ w g d + ENNReal.ofReal ε * (1 + F.Z₂ w g d))
local notation "J" => ENNReal.ofReal (multiplierCost CL)

def scaleCost (c k : ℝ≥0∞) := c * ((1+12*c)*(2*k))

def accelerationCost (c k j l t : ℝ≥0∞) :=
  l*t + 2*(l*(scaleCost c k*(scaleCost c k*(29*c^2*2)))) +
    2*(l*(scaleCost c k*firstCost c k)) + l*secondCost c k j

def totalCost (c k j l t : ℝ≥0∞) :=
  accelerationCost c k j l t + c*(5*k^2)*(l*(29*c^2*2)) +
    2*(c*(2*k)*k*2) + c*j*(9*c^2)*2

theorem accelerationCost_finite :
    accelerationCost C K J R (lapseCost CL) < ⊤ := by
  have ht := lapseCost_finite CL
  have hs : scaleCost C K < ⊤ := by unfold scaleCost; finiteness
  have hu : firstCost C K < ⊤ := by unfold firstCost; finiteness
  have hv : secondCost C K J < ⊤ := by unfold secondCost gradCost; finiteness
  unfold accelerationCost
  finiteness

private theorem cost_le (c k j l t e u y : ℝ≥0∞) (he : e ≤ 1) (hy : 1 ≤ y) :
    let S := u + e*y
    l*(t*e*u) +
      (l*(scaleCost c k * (scaleCost c k * (29*c^2*2*e))) +
        l*(scaleCost c k * (scaleCost c k * (29*c^2*2*e)))) +
      (l*(scaleCost c k * (firstCost c k*e)) + l*(scaleCost c k * (firstCost c k*e))) +
      l*(secondCost c k j*S) ≤ accelerationCost c k j l t * S := by
  intro S
  have hu : e*u ≤ S := (mul_le_of_le_one_left zero_le he).trans le_self_add
  have hv : e ≤ S := (le_mul_of_one_le_right zero_le hy).trans le_add_self
  calc
    _ = l*t*(e*u) + 2*(l*(scaleCost c k*(scaleCost c k*(29*c^2*2))))*e +
        2*(l*(scaleCost c k*firstCost c k))*e + l*secondCost c k j*S := by ring
    _ ≤ _ := by
      unfold accelerationCost
      simp only [add_mul]
      gcongr

include H hε

theorem acceleration :
    Vec F w (F.δα w g d 2) (accelerationCost C K J R (lapseCost CL) * b) := by
  have hv := H.inverse.regular_v H.ambient d
  have hc (s : ℝ) (hs : s ∈ times 2) := v_coefficient H hε d hs
  have h₀ : (1+12*C)*(2*K) < ⊤ := by finiteness
  have hw := (lapse_product H hε d).power H hε (by decide : (2:ℕ) ∈ Icc 1 3)
  have ht := ((p_bound H hε w).smul H hv h₀ hc).smul H hv h₀ hc
  have hu := ht.power H hε (by decide : (3:ℕ) ∈ Icc 1 3)
  have h₁ := ((delta_first H hε d).smul H hv h₀ hc).power H hε
    (by decide : (2:ℕ) ∈ Icc 1 3)
  have h₂ := (delta_second H hε d).power H hε (by decide : (1:ℕ) ∈ Icc 1 3)
  have h := ((hw.sub (hu.add hu)).add (h₁.add h₁)).sub h₂
  refine (h.congr (regular_alpha H d 2) ?_).enlarge ?_
    (cost_le C K J R (lapseCost CL) δ A L (ENNReal.ofReal_le_one.mpr H.ambient.unit) le_self_add)
  · intro y hy
    rw [(acceleration_variations H d hy).2]
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply',reciprocal,pow_one]
    module
  · exact ENNReal.mul_lt_top accelerationCost_finite (budget_finite H d)

omit H hε in
private theorem final_cost (c k j l t e u y : ℝ≥0∞) (hy : 1 ≤ y) :
    let S := u + e*y
    accelerationCost c k j l t * S + c*(5*k^2)*(l*(29*c^2*2*e)) +
      (c*(2*k)*k*2*e + c*(2*k)*k*2*e) + c*j*(9*c^2)*2*(e*y) ≤
      totalCost c k j l t * S := by
  intro S
  have hv : e ≤ S := (le_mul_of_one_le_right zero_le hy).trans le_add_self
  have hz : e*y ≤ S := le_add_self
  calc
    _ = accelerationCost c k j l t * S + c*(5*k^2)*(l*(29*c^2*2))*e +
      2*(c*(2*k)*k*2)*e + c*j*(9*c^2)*2*(e*y) := by ring
    _ ≤ _ := by
      unfold totalCost
      simp only [add_mul]
      gcongr

theorem integrated :
    mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w Z)) ≤
      totalCost C K J R (lapseCost CL) * b := by
  have ha := acceleration H hε d
  have hp := (p_bound H hε w).power H hε (by decide : (1:ℕ) ∈ Icc 1 3)
  have hh := hp.smul H (regular_squareW H d) (show 5*K^2 < ⊤ by finiteness)
    (fun _ hs => squareW_coeff H hε d hs)
  have ht := T_W H hε d
  have hu := ((ha.add hh).sub (ht.add ht)).sub (theta_Z H hε d)
  have hz := Forcing.regular_vectorN H (H.inverse.regular_Z H.ambient d)
  refine (hu.congr hz ?_).bound.trans
    (final_cost C K J R (lapseCost CL) δ A L le_self_add)
  intro y hy
  rw [normal_expansion H d hy,H.alpha_eq hy]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply',squareW,reciprocal,pow_one]
  module

end Curvature.Initial.ForcedStrip.SecondNormal.Half
