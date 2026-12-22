import Curvature.Initial.ForcedStrip.Forcing.JointEstimate.Assemble
import Curvature.Initial.ForcedStrip.Forcing.Weak.Coefficients

/-!
# Negative three-halves estimate for the normal derivative of J

Lemma 49.16 (`st:initial-angular:r-forcing`), part 3. Combine the two
weak products involving Nq with the divergence, regular product
and compact constraint terms. All constants are fixed by CL.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field)

def jointCost (CL : ℝ) :=
  CL + (JointEstimate.allowance CL (weakCost CL)).toReal

theorem jointCost_pos {CL : ℝ} (hc : 1 ≤ CL) : 0 < jointCost CL :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hc) ENNReal.toReal_nonneg

theorem joint_bound {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w) :
    Negative F w (F.nScalar g w (J F g k w d))
      (ENNReal.ofReal (jointCost CL) * ENNReal.ofReal ε *
        (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)) := by
  have hc := zero_le_one.trans H.ambient.constant
  have hu := JointEstimate.allowance_finite CL (weakCost_finite CL)
  refine (JointEstimate.assemble H hsmall d (trace_Q H hsmall d) (h_Q H hsmall d)).enlarge ?_
  refine mul_le_mul_left (mul_le_mul_left ?_ _) _
  rw [jointCost,ENNReal.ofReal_add hc ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hu.ne]
  exact le_add_self

end Curvature.Initial.ForcedStrip.Forcing
