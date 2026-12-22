import Curvature.Initial.ForcedStrip.First.Closure

/-!
# All the derivative and trace terms in the first angular estimate

Theorem 49.24 (`st:initial-angular:first-theorem`). The graph estimate
controls the Cartesian remainder and the derivative of W along N at
order one half. Apply (P4) separately for the ordinary trace of the
angular second form, including both caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.First
open Angular (Sphere)
open Parabolic.Graph (Field)
open Phase (coordinate)
open Norms (timeSup leafLp stripLp stripSup mixedComponents horizontal)
open Low (vectorSize)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

section
variable (F : Phase) (g : Field) (w : Sphere) (d : Direction w)
local notation "W" => F.W w g d
local notation "Y" => F.vectorDLength g w W

/-- The nine terms of equation `repair:initial-angular:first-extra`. -/
def extra :=
  timeSup (fun s => leafLp F g w s 2 Y) + stripLp F g w 2 Y + stripLp F g w 4 Y +
    stripLp F g w 2 (F.vectorPPLength g w W) +
    mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w W)) +
    horizontal F w 2 2 (coordinate (F.firstRemainder w g d)) +
    horizontal F w ⊤ (5/4) (coordinate (F.firstRemainder w g d)) +
    stripSup F w (fun x => ‖W x - d.e‖) + F.traceNorm w (F.T₁ w g d)

theorem parts_le :
    F.A₁ w g d + F.firstThetaSize w g d + ordinary F g w d + extra F g w d ≤
      combined F g w d +
        (timeSup (fun s => leafLp F g w s 2 Y) + stripLp F g w 2 Y + stripLp F g w 4 Y +
          stripLp F g w 2 (vectorSize g (F.vectorN g w W))) +
        F.traceNorm w (F.T₁ w g d) := by
  refine le_trans (le_self_add (b := stripLp F g w 2 (F.tensorPLength g w (F.T₁ w g d)) +
    stripLp F g w 2 (vectorSize g (F.vectorN g w W)))) ?_
  have he : F.firstRemainder w g d = W - fun _ => d.e := rfl
  unfold combined FirstNormal.jointSize VectorTrace.resultSize extra
  rw [he]
  exact le_of_eq (by ring)

end

def sumCost (CL C : ℝ) :=
  scale CL C + FirstNormal.constant CL * (scale CL C + 1) + CL * scale CL C

def constantOf (CL C : ℝ) := 4 + 4 * sumCost CL C

theorem sumCost_pos {CL C : ℝ} (hc : 1 ≤ CL) (hC : 0 ≤ C) : 0 < sumCost CL C := by
  have hp := zero_lt_one.trans_le hc
  have hl := zero_lt_one.trans_le (scale_one hc hC)
  have hn := FirstNormal.constant_pos hc
  unfold sumCost
  positivity

theorem constantOf_four {CL C : ℝ} (hc : 1 ≤ CL) (hC : 0 ≤ C) : 4 ≤ constantOf CL C :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (sumCost_pos hc hC).le)

variable {τ : Types} {CL ε C : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hC : 0 ≤ C) (hε : ε ≤ thresholdOf CL C) (d : Direction w)

local notation "B" => total F g w d
local notation "A" => F.A₁ w g d
local notation "T" => F.firstThetaSize w g d
local notation "M" => F.M₁ w g d
local notation "δ" => ENNReal.ofReal ε
local notation "R" => ENNReal.ofReal (scale CL C)
local notation "C₁" => ENNReal.ofReal (constantOf CL C)

include H

theorem theta_trace :
    F.traceNorm w (F.T₁ w g d) ≤ ENNReal.ofReal CL * T :=
  H.calculus.traces.trace w τ.covariant _ (H.inverse.regular_T₁ H.ambient d)
    (H.closure_finite d).2.1

include hC hε

theorem sum_bound (hsource : source F g w d ≤ ENNReal.ofReal C * δ * B) :
    A + T + ordinary F g w d + extra F g w d ≤ ENNReal.ofReal (sumCost CL C) * δ * B := by
  have hj := (le_min_iff.mp hε).1
  have ht := combined_bound H hC d hj hsource
  have ha : T + A ≤ R * δ * B := by
    rw [add_comm]
    exact le_self_add.trans (le_self_add.trans ht)
  have hm : M ≤ B := le_self_add.trans le_self_add
  have hd := (FirstNormal.derivative H (le_min_iff.mp hj).1 d).1
  have hd' := hd.trans (mul_le_mul_right (add_le_add ha (mul_le_mul_right hm δ)) _)
  have hh := (theta_trace H d).trans (mul_le_mul_right (le_self_add.trans ha) _)
  refine (parts_le F g w d).trans ((add_le_add (add_le_add ht hd') hh).trans_eq ?_)
  have hc := zero_lt_one.trans_le H.ambient.constant
  have hs := zero_lt_one.trans_le (scale_one H.ambient.constant hC)
  have hn := FirstNormal.constant_pos H.ambient.constant
  unfold sumCost
  simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_add,ENNReal.ofReal_one]
  ring

theorem sum_after_absorption (hsource : source F g w d ≤ ENNReal.ofReal C * δ * B) :
    A + T + ordinary F g w d + extra F g w d ≤ C₁ * δ := by
  have hb := total_le_four H hC d hε hsource
  refine (sum_bound H hC hε d hsource).trans
    ((mul_le_mul_right hb _).trans (le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) :
        4 * sumCost CL C ≤ constantOf CL C)) δ)))
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)

/-- Use the explicit joint source estimate with the same constant C
that was used to choose the uniform threshold. -/
theorem estimate_of_source (hsource : source F g w d ≤ ENNReal.ofReal C * δ * B) :
    A + T ≤ C₁ * δ ∧ M ≤ C₁ ∧ extra F g w d ≤ C₁ * δ ∧ ordinary F g w d ≤ C₁ * δ := by
  have hs := sum_after_absorption H hC hε d hsource
  have hm := total_le_four H hC d hε hsource
  have hc : (4:ℝ≥0∞) ≤ C₁ := by
    simpa using ENNReal.ofReal_le_ofReal (constantOf_four H.ambient.constant hC)
  exact ⟨le_self_add.trans (le_self_add.trans hs),
    (le_self_add.trans (le_self_add.trans hm)).trans hc,
    le_add_self.trans hs,le_add_self.trans (le_self_add.trans hs)⟩

end Curvature.Initial.ForcedStrip.First
