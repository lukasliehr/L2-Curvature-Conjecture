import Curvature.Initial.ForcedStrip.SecondNormal.Half.Acceleration

/-!
# Half-order bound for the normal derivative of Z

Step 2 of Lemma 49.26 (`st:initial-angular:Z-bounds`). All multiplier
constants are fixed by CL and the previously selected first-order
estimate. No second derivative of Z enters the coefficients.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field)
open Phase (coordinate)
open Norms (mixedComponents)

def halfCoefficient (CL : ℝ) :=
  Half.totalCost (ENNReal.ofReal CL) (ENNReal.ofReal (First.constant CL))
    (ENNReal.ofReal (multiplierCost CL)) (ENNReal.ofReal (LapseMultipliers.constant CL))
    (Half.lapseCost CL)

theorem halfCoefficient_finite (CL : ℝ) : halfCoefficient CL < ⊤ := by
  have hh := Half.accelerationCost_finite (CL := CL)
  unfold halfCoefficient Half.totalCost
  finiteness

def halfCost (CL : ℝ) := CL + (halfCoefficient CL).toReal

theorem halfCost_pos {CL : ℝ} (hc : 1 ≤ CL) : 0 < halfCost CL :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hc) ENNReal.toReal_nonneg

theorem normal_half {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w) :
    mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w (F.Z w g d))) ≤
      ENNReal.ofReal (halfCost CL) * (F.A₂ w g d + ENNReal.ofReal ε * (1 + F.Z₂ w g d)) := by
  refine (Half.integrated H hε d).trans (mul_le_mul_left ?_ _)
  rw [halfCost,ENNReal.ofReal_add (zero_le_one.trans H.ambient.constant) ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (halfCoefficient_finite CL).ne]
  exact le_add_self

end Curvature.Initial.ForcedStrip.SecondNormal
