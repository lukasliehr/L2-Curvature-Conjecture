import Curvature.Initial.ForcedStrip.Forcing.Principal
import Curvature.Initial.ForcedStrip.Forcing.JointEstimate
import Curvature.Initial.ForcedStrip.Forcing.ProductEstimate

/-!
# Joint estimate for the first lapse forcing and its normal derivative

Lemma 49.16 (`st:initial-angular:r-forcing`). Add the order-zero
bound for v to the three contributions to the equation for r.
Both estimates use the same threshold for the reciprocal lapse
multipliers. The smaller threshold for the graph estimate does
not enter this step.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (mixedH)

def normalCost (CL : ℝ) := principalCost CL + jointCost CL + productCost CL
def constant (CL : ℝ) := First.constant CL + normalCost CL

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hε : ε ≤ FirstThresholds.first CL) (d : Direction w)

theorem normalCost_pos (hc : 1 ≤ CL) : 0 < normalCost CL :=
  add_pos (add_pos (principalCost_pos hc) (jointCost_pos hc)) (productCost_pos hc)

theorem constant_pos (hc : 1 ≤ CL) : 0 < constant CL :=
  add_pos (First.constant_pos hc) (normalCost_pos hc)

include H hε

theorem normal_bound :
    mixedH F w 2 (-3/2) (F.L g w (F.r w g d)) ≤
      ENNReal.ofReal (normalCost CL) * ENNReal.ofReal ε *
        (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d) := by
  have hc := H.ambient.constant
  have hs := FirstThresholds.small hc hε
  have ht := ((principal_bound H hs d).add (joint_bound H hs d)).add (product_bound H hs d)
  refine (ht.congr (fun _ hx => (L_r_principal H d hx).symm)).bound.trans_eq ?_
  rw [normalCost,ENNReal.ofReal_add (add_pos (principalCost_pos hc) (jointCost_pos hc)).le
    (productCost_pos hc).le,ENNReal.ofReal_add (principalCost_pos hc).le (jointCost_pos hc).le]
  ring

theorem bound :
    mixedH F w 2 0 (F.L g w (F.v w g d)) +
      mixedH F w 2 (-3/2) (F.L g w (F.r w g d)) ≤
      ENNReal.ofReal (constant CL) * ENNReal.ofReal ε *
        (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d) := by
  refine (add_le_add (first_bound H hε d) (normal_bound H hε d)).trans_eq ?_
  rw [constant,ENNReal.ofReal_add (First.constant_pos H.ambient.constant).le
    (normalCost_pos H.ambient.constant).le,add_mul,add_mul]

end Curvature.Initial.ForcedStrip.Forcing
