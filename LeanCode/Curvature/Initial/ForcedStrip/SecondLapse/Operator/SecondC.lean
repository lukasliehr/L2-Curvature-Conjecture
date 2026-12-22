import Curvature.Initial.ForcedStrip.SecondLapse.Operator.Directions
import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Hessian
import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Mean

/-!
# Second coefficient variation on the lapse

For `st:initial-angular:second-A` pair the two Hessian slot bounds
with the three mean-curvature products. The normal component of Z
has already been isolated in the mixed Hessian estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open Norms (timeSup leafH leafLp stripSup stripLp mixedH mixedLp magnitude)
open Low (vectorSize)
open LapseMultipliers (reciprocal)
open Forcing (MixedEstimate)
open VectorTrace.Elliptic (form_le)
open VectorTrace (regular_dP regular_prod)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Operator

def secondCost (CL C₁ : ℝ) : ℝ≥0∞ :=
  let L := ENNReal.ofReal CL
  let C := ENNReal.ofReal C₁
  2 * Weak.wwHessianCost CL C₁ + 2 * Weak.nzHessianCost CL C₁ +
    4 * (L+2*C^2+2) * L + 24 * L^2 * C^2 + 24 * L^2

theorem secondCost_finite (CL C₁ : ℝ) : secondCost CL C₁ < ⊤ := by
  have hw := Weak.wwHessianCost_lt_top CL C₁
  have hz := Weak.nzHessianCost_lt_top CL C₁
  unfold secondCost
  finiteness

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {x : Ambient} {f : Ambient → ℝ} {V : Ambient → Ambient} {d : Direction w}
  (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
  (hfirst : First.Output F g w d ε C₁) (hM : Size F g w d M)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "a" => F.a g w
local notation "p" => F.dP g w (F.a g w)
local notation "v" => F.v w g d
local notation "b" => F.secondLapse w g d
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "E" => F.laplaceP g w (F.a g w)
local notation "θ" => F.thetaArray g w
local notation "H₁" => F.H₁ w g d
local notation "H₂" => F.H₂ w g d
local notation "Dₙ" => F.nScalar g w
local notation "Dₓ" => fderivWithin ℝ
local notation "S" => F.S w
local notation "Δ" => F.laplaceP g w
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal C₁
local notation "L" => ENNReal.ofReal CL
local notation "m" => ENNReal.ofReal M
local notation "A₀" => ENNReal.ofReal (CL*ε)
local notation "R" => ENNReal.ofReal (LapseMultipliers.constant CL)
local notation "G₀" => ENNReal.ofReal (FirstNormal.gradientCost CL)

include H hsmall hfirst hM

theorem second_c :
    Half F w (secondC F g w d) (secondCost CL C₁ * δ * m) := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hq := MixedEstimate.of_leaf H
    ((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn (Factors.q_four H w)
  have he := MixedEstimate.four_four H (Factors.H₂_regular H d).smooth.continuousOn
    (Factors.mean_second_four H hsmall hfirst hM) hq
  have hw := W_action H hfirst ha (p_area H w (Factors.p_four H w))
  have hz := Z_action H hM (Factors.p_four H w) (Factors.q_four H w) (by norm_num)
  have hl : A₀ ≤ L := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
    (zero_le_one.trans H.ambient.constant) H.ambient.unit)
  have h₁ : timeSup (fun s => leafLp F g w s 4 H₁) ≤ 3 * (L*C) :=
    (Factors.mean_first_four H hfirst).trans (mul_le_mul_right (mul_le_mul_right
      (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit)) _) _)
  have ht := MixedEstimate.four_four H
    (Forcing.First.H₁_regular H d).smooth.continuousOn h₁ hw
  have hu := MixedEstimate.four_four H
    ((H.inverse.joint_H H.ambient).restrict w).smooth.continuousOn
    ((Factors.mean_four H w).trans (mul_le_mul_right hl _)) hz
  have hh := (Weak.hessian_WW H hsmall hfirst).enlarge
    (le_mul_of_one_le_right zero_le hM.one)
  have hW := (twice_half hh).neg
  have hZ := twice_half (Weak.hessian_NZ H hsmall hfirst hM)
  have hb := (twice_half (Half.of_two H hsmall ht)).enlarge
    (le_mul_of_one_le_right zero_le hM.one)
  have hr := ((((hW.sub hZ).sub (Half.of_two H hsmall he)).sub hb).sub
    (Half.of_two H hsmall hu))
  refine (hr.enlarge (le_of_eq ?_)).congr ?_
  · rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
    unfold secondCost
    ring
  · intro y _
    dsimp only [secondC]
    ring

end Operator
end Curvature.Initial.ForcedStrip.SecondLapse
