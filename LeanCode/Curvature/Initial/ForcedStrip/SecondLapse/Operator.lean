import Curvature.Initial.ForcedStrip.SecondLapse.Operator.FirstC
import Curvature.Initial.ForcedStrip.SecondLapse.Operator.SecondC
import Curvature.Initial.ForcedStrip.SecondLapse.Operator.Leading

/-!
# The operator forcing in the second lapse variation

Lemma 49.25 (`st:initial-angular:second-A`), part 2.
Combine the coefficient variations at the same direction. All numerical
costs are chosen before the strip datum, the angle and the size M.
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

def totalCost (CL C₁ : ℝ) : ℝ≥0∞ :=
  let L := ENNReal.ofReal CL
  let C := ENNReal.ofReal C₁
  let R := ENNReal.ofReal (LapseMultipliers.constant CL)
  leadingCost L C (ENNReal.ofReal (FirstNormal.gradientCost CL)) R +
    2 * R * (2 * Weak.wrCost CL C₁ + 2 * lowerCost L C (L^2*C) (L*C)) +
    4 * R * C * aCost L C + R * secondCost CL C₁

theorem finite (CL C₁ : ℝ) : totalCost CL C₁ < ⊤ := by
  have hw := Weak.wrCost_lt_top CL C₁
  have h₂ := secondCost_finite CL C₁
  simp only [totalCost,ENNReal.add_lt_top]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂⟩
  · unfold leadingCost
    finiteness
  · refine ENNReal.mul_lt_top (by finiteness) (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by finiteness) hw,?_⟩)
    unfold lowerCost
    finiteness
  · unfold aCost lowerCost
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

theorem total : Half F w (operator F g w d) (totalCost CL C₁ * δ * m) := by
  have hv := H.inverse.regular_v H.ambient d
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have h₀ := leading H hsmall hfirst hM
  have h₁ := twice_half (Half.inverse H hsmall (first_v H hsmall hfirst)
    (firstC_smooth H d hv))
  have hm := MixedEstimate.left_bound H (first_a H hsmall hfirst)
    hv.smooth.continuousOn (v_sup H hfirst)
  have h₂ := twice_half (Half.lapse H hsmall (by decide : (2:ℕ) ∈ Icc 1 3)
    (Half.of_two H hsmall hm) (hv.smooth.mul (firstC_smooth H d ha)))
  have h₃ := Half.inverse H hsmall (second_c H hsmall hfirst hM) (secondC_smooth H d)
  have h₄ := h₁.enlarge (le_mul_of_one_le_right zero_le hM.one)
  have h₅ := h₂.enlarge (le_mul_of_one_le_right zero_le hM.one)
  refine (((h₀.add h₄).sub h₅).add h₃).enlarge (le_of_eq ?_)
  unfold totalCost
  ring

end Operator

def operatorCost (CL C₁ : ℝ) := 1 + (Operator.totalCost CL C₁).toReal

theorem operatorCost_pos (CL C₁ : ℝ) : 0 < operatorCost CL C₁ := by
  unfold operatorCost
  positivity

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {x : Ambient} {f : Ambient → ℝ} {V : Ambient → Ambient} {d : Direction w}
  (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
  (hfirst : First.Output F g w d ε C₁) (hM : Size F g w d M)

include H hsmall hfirst hM

theorem operator_bound :
    Half F w (operator F g w d) (ENNReal.ofReal (operatorCost CL C₁) *
      ENNReal.ofReal ε * ENNReal.ofReal M) := by
  refine (Operator.total H hsmall hfirst hM).enlarge
    (mul_le_mul_left (mul_le_mul_left ?_ _) _)
  rw [operatorCost,ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Operator.finite CL C₁).ne]
  exact le_add_self

end Curvature.Initial.ForcedStrip.SecondLapse
