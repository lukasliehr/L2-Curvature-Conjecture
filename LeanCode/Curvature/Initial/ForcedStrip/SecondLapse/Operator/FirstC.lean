import Curvature.Initial.ForcedStrip.SecondLapse.Operator.Directions
import Curvature.Initial.ForcedStrip.SecondLapse.Weak

/-!
# First coefficient variations on a and v

For `st:initial-angular:second-A` use the same three lower products
on each frozen input. Only W acting on r requires a negative-order
norm. Keeping C₁a in the mixed second norm permits multiplication
by the supremum of v.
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

def lowerCost (L C A B : ℝ≥0∞) := 2 * (C * (L*A)) + 3 * (L*C) * B + 3 * L * (C*A)
def aCost (L C : ℝ≥0∞) := lowerCost L C (2*L) (2*L) + 2 * (C * (2*L))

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

include H hfirst

theorem first_lower {A B : ℝ≥0∞} (hf : Regular S f)
    (ht : MixedEstimate F g w 4 (vectorSize g (F.dP g w f)) (A*δ))
    (hn : MixedEstimate F g w 4 (Dₙ f) (B*δ)) :
    MixedEstimate F g w 2 (firstLower F g w d f) (lowerCost L C A B * δ) := by
  have hh := Forcing.First.H₁_regular H d
  have hm := (H.inverse.joint_H H.ambient).restrict w
  have h₀ : A₀ ≤ L := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
    (zero_le_one.trans H.ambient.constant) H.ambient.unit)
  have he : timeSup (fun s => leafLp F g w s 4 H₁) ≤ 3 * (L * C) :=
    (Factors.mean_first_four H hfirst).trans (mul_le_mul_right (mul_le_mul_right
      (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr H.ambient.unit)) _) _)
  have h₁ := (theta_term H hfirst hf ht).enlarge
    (mul_le_mul_right (mul_le_mul_left h₀ (A*δ)) C)
  have h₂ := MixedEstimate.four_four H hh.smooth.continuousOn he hn
  have h₃ := MixedEstimate.four_four H hm.smooth.continuousOn
    ((Factors.mean_four H w).trans (mul_le_mul_right h₀ _)) (W_action H hfirst hf ht)
  exact (sub_two H (sub_two H (twice_two H h₁) h₂) h₃).enlarge
    (le_of_eq (by unfold lowerCost; ring))

include hsmall in
theorem first_v :
    Half F w (firstC F g w d v)
      ((2 * Weak.wrCost CL C₁ + 2 * lowerCost L C (L^2*C) (L*C)) * δ) := by
  have hv := H.inverse.regular_v H.ambient d
  have ht := (Factors.dv_four H hfirst).enlarge
    (le_of_eq (mul_assoc (L^2) C δ).symm)
  have hn := (Factors.r_four H hfirst).enlarge
    (le_of_eq (mul_assoc L C δ).symm)
  have hu := first_lower H hfirst hv ht hn
  have hw := (twice_half (Weak.Wr H hfirst)).neg
  have h := hw.add (Half.of_two H hsmall hu)
  refine (h.enlarge (le_of_eq ?_)).congr ?_
  · ring
  · intro y _
    change -(2 * Dₓ r S y (W y)) + firstLower F g w d v y = firstC F g w d v y
    rw [firstC,Phase.r,neg_mul]

include hsmall

theorem first_a :
    MixedEstimate F g w 2 (firstC F g w d a) (aCost L C * δ) := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hq := (H.inverse.joint_q H.ambient).restrict w
  have hp := p_area H w (Factors.p_four H w)
  have hn := MixedEstimate.of_leaf H hq.smooth.continuousOn (Factors.q_four H w)
  have he : A₀ * 2 ≤ 2*L*δ := le_of_eq (by
    rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
    ring)
  have hu := first_lower H hfirst ha (hp.enlarge he) (hn.enlarge he)
  have hw := twice_two H (W_action H hfirst hq (Factors.dq_two H hsmall w))
  have hh := sub_two H hu hw
  refine (MixedEstimate.mono_norm H hh (firstC_smooth H d ha).continuousOn ?_).enlarge ?_
  · intro y _
    rw [firstC,Phase.q,neg_mul,add_comm,← sub_eq_add_neg]
  · unfold aCost
    rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
    exact le_of_eq (by ring)

end Operator
end Curvature.Initial.ForcedStrip.SecondLapse
