import Curvature.Initial.ForcedStrip.SecondLapse.Operator.Directions
import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Lapse

/-!
# Directional and scalar Laplacian terms in the second variation

For `st:initial-angular:second-A`, the product of the second lapse
variation with Δa uses the fourth and second spatial norms. Apply the
reciprocal multiplication only after passing to order minus one half.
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

def leadingCost (L C G R : ℝ≥0∞) :=
  8 * C^2 * G + 8 * L + 32 * R * L * C^2 + 116 * R * L^3 + 464 * R * L * C^2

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

theorem leading :
    Half F w (fun x =>
      -(2 * Dₓ v S x (W x)) - Dₓ a S x (Z x) -
      2 * (((a x)⁻¹)^2 * (v x * Δ v x)) - ((a x)⁻¹)^2 * (b x * E x) +
      2 * (((a x)⁻¹)^3 * (v x * (v x * E x))))
      (leadingCost L C G₀ R * δ * m) := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hv := H.inverse.regular_v H.ambient d
  have hb := H.inverse.regular_secondLapse H.ambient d
  have hE := Forcing.laplace_smooth H ha
  have hV := Forcing.laplace_smooth H hv
  have hu := hv.smooth.continuousOn
  have hm := v_sup H hfirst
  have he := Factors.laplace_a H hsmall w
  have h₂ : (2:ℕ) ∈ Icc 1 3 := by decide
  have h₃ : (3:ℕ) ∈ Icc 1 3 := by decide
  have hw := (twice_half (Half.of_two H hsmall
    (W_action H hfirst hv (Factors.dv_two H hsmall hfirst)))).neg
  have hz := Half.of_two H hsmall
    (Z_action H hM (Factors.p_two H w) (Factors.q_two H w) (by norm_num))
  have hd := MixedEstimate.left_bound H (Factors.laplace_v H hsmall hfirst) hu hm
  have h₁ := twice_half (Half.lapse H hsmall h₂ (Half.of_two H hsmall hd) (hv.smooth.mul hV))
  have hq := MixedEstimate.four_two H hb.smooth.continuousOn (Factors.second_four H hM) he
  have hh := Half.lapse H hsmall h₂
    (Half.of_four_thirds H hq (hb.smooth.mul hE)) (hb.smooth.mul hE)
  have ht := MixedEstimate.left_bound H (MixedEstimate.left_bound H he hu hm) hu hm
  have h₄ := twice_half (Half.lapse H hsmall h₃ (Half.of_two H hsmall ht)
    (hv.smooth.mul (hv.smooth.mul hE)))
  have hh₀ := hw.enlarge (le_mul_of_one_le_right zero_le hM.one)
  have hh₁ := h₁.enlarge (le_mul_of_one_le_right zero_le hM.one)
  have hh₄ := h₄.enlarge (le_mul_of_one_le_right zero_le hM.one)
  refine ((((hh₀.sub hz).sub hh₁).sub hh).add hh₄).enlarge (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  unfold leadingCost
  ring

end Operator
end Curvature.Initial.ForcedStrip.SecondLapse
