import Curvature.Initial.ForcedStrip.SecondLapse.Factors
import Curvature.Initial.ForcedStrip.SecondLapse.Source
import Curvature.Initial.ForcedStrip.SecondLapse.Operator

/-!
# Second variation of the lapse in the parabolic norms

Lemma 49.25 (`st:initial-angular:second-A`). The finite real M is
introduced after the constants. The parabolic inequality applies
only after proving finiteness of the negative half-order source.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (timeSup leafH mixedH)

def forcingCost (CL : ℝ) :=
  sourceCost CL (First.constant CL) + operatorCost CL (First.constant CL)

def constant (CL : ℝ) := CL * forcingCost CL

variable {τ : Types} {CL ε M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL)
  {d : Direction w} (hM : Size F g w d M)

theorem forcingCost_pos (hc : 1 ≤ CL) : 0 < forcingCost CL :=
  add_pos (sourceCost_pos hc _) (operatorCost_pos _ _)

theorem constant_pos (hc : 1 ≤ CL) : 0 < constant CL :=
  mul_pos (zero_lt_one.trans_le hc) (forcingCost_pos hc)

local notation "b" => F.secondLapse w g d
local notation "δ" => ENNReal.ofReal ε
local notation "m" => ENNReal.ofReal M

include H hε hM

theorem forcing :
    Half F w (F.L g w b) (ENNReal.ofReal (forcingCost CL) * δ * m) := by
  have hc := H.ambient.constant
  have hs := First.small hc hε
  have h₁ := First.estimate H hε d
  have h := (source_bound H hs h₁ hM).add (operator_bound H hs h₁ hM)
  refine (h.congr ?_).enlarge ?_
  · intro x hx
    refine FirstNormal.closed_eq h.continuous
      (Forcing.First.L_continuous H (H.inverse.regular_secondLapse H.ambient d)) ?_ hx
    intro y hy
    rw [H.second_variation d hy,Fw_eq H d hy,operator_eq H d hy]
    ring
  · rw [forcingCost,ENNReal.ofReal_add (sourceCost_pos hc _).le (operatorCost_pos _ _).le]
    exact le_of_eq (by ring)

theorem estimate :
    mixedH F w 2 (3/2) b + timeSup (fun s => leafH F w s (1/2) b) +
      mixedH F w 2 (-1/2) (F.nScalar g w b) ≤ ENNReal.ofReal (constant CL) * δ * m := by
  have hh := (forcing H hε hM).bound
  have he := H.calculus.angular.second w d (fun _ hx => (H.incoming_zero d hx).2.1)
    (hh.trans_lt (by finiteness))
  rw [Phase.parabolicSize,show (-1:ℝ)/2 + 2 = 3/2 by norm_num,
    show (-1:ℝ)/2 + 1 = 1/2 by norm_num] at he
  refine he.trans ((mul_le_mul_right hh _).trans_eq ?_)
  rw [constant,ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  ring

theorem closure :
    F.A₂ w g d ≤ ENNReal.ofReal (constant CL) * δ * m :=
  (add_le_add (add_le_add le_rfl (Norms.mixedH_top_le
    (H.inverse.regular_secondLapse H.ambient d) _)) le_rfl).trans (estimate H hε hM)

theorem trace_bound :
    timeSup (fun s => leafH F w s (1/2) b) ≤ ENNReal.ofReal (constant CL) * δ * m :=
  le_add_self.trans (le_self_add.trans (estimate H hε hM))

end Curvature.Initial.ForcedStrip.SecondLapse
