import Curvature.Initial.ForcedStrip.Forcing.ProductEstimate.Assemble
import Curvature.Initial.ForcedStrip.Forcing.Weak.Coefficients

/-!
# Negative three-halves estimate for the normal derivative of P

Lemma 49.16 (`st:initial-angular:r-forcing`), part 4. The numerical
cost depends only on the strip parameter. The estimate uses the
first threshold throughout, before the second derivative estimates
of the angular normal.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing

open Angular (Sphere)
open Parabolic.Graph (Field)
open ProductEstimate (allowance allowance_finite)

def productCost (CL : ℝ) := CL + (allowance CL (weakCost CL)).toReal

theorem productCost_pos {CL : ℝ} (hc : 1 ≤ CL) : 0 < productCost CL :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hc) ENNReal.toReal_nonneg

theorem product_bound {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w) :
    Negative F w (F.nScalar g w (P F g k w d))
      (ENNReal.ofReal (productCost CL) * ENNReal.ofReal ε *
        (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)) := by
  refine (ProductEstimate.assemble H hsmall d (k_dPr H hsmall d)
    (k_Q H hsmall d) (trace_Q H hsmall d)).enlarge ?_
  refine mul_le_mul_left (mul_le_mul_left ?_ _) _
  rw [productCost,ENNReal.ofReal_add (zero_le_one.trans H.ambient.constant) ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (allowance_finite CL (weakCost_finite CL)).ne]
  exact le_add_self

end Curvature.Initial.ForcedStrip.Forcing
