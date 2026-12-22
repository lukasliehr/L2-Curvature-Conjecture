import Curvature.Initial.ForcedStrip.SecondNormal.Derivatives.Endomorphism
import Curvature.Initial.ForcedStrip.SecondNormal.Acceleration

/-!
# The derivative terms of the graph data for Z

In `st:initial-angular:Z-bounds` use the selected first angular
theorem and its single uniform constant. The term from the second
lapse gradient costs A₂, while the products with Z are bounded by
ε times 1 + Z₂.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (stripLp)
open Low (vectorSize)
open VectorTrace (normalForm)

def derivativeTotal (CL : ℝ) :=
  Derivatives.totalCost (ENNReal.ofReal CL) (ENNReal.ofReal (First.constant CL))
    (ENNReal.ofReal (multiplierCost CL))
    (ENNReal.ofReal (accelerationCost CL (First.constant CL)))

theorem derivativeTotal_finite (CL : ℝ) : derivativeTotal CL < ⊤ :=
  Derivatives.finite ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top

def derivativeCost (CL : ℝ) : ℝ := CL + (derivativeTotal CL).toReal

theorem derivativeCost_pos {CL : ℝ} (hc : 1 ≤ CL) : 0 < derivativeCost CL :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hc) ENNReal.toReal_nonneg

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)

local notation "T" => F.T₂ w g d
local notation "β" => B F g w d

include H hε

theorem derivative_bound :
    stripLp F g w 2 (vectorSize g (F.dP g w (VectorTrace.trace g T))) +
      stripLp F g w 2 (F.tensorPLength g w (normalForm F g w T)) +
      stripLp F g w 2 (F.tensorPLength g w β) ≤
    ENNReal.ofReal (derivativeCost CL) * (F.A₂ w g d +
      ENNReal.ofReal ε * (1 + F.Z₂ w g d)) := by
  have hs := First.small H.ambient.constant hε
  have ho := First.estimate H hε d
  have he := Derivatives.total H hε d (alpha_derivative H hs ho)
    (delta_four H hs ho) (delta_derivative H hs ho)
  rw [derivativeCost,ENNReal.ofReal_add (zero_le_one.trans H.ambient.constant)
    ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (derivativeTotal_finite CL).ne]
  exact he.trans (mul_le_mul_left le_add_self _)

end Curvature.Initial.ForcedStrip.SecondNormal
