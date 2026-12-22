import Curvature.Initial.ForcedStrip.Forcing.Principal.Terms

/-!
# The principal forcing at order minus three halves

In `st:initial-angular:r-forcing`, sum the scalar, weighted divergence
and weak pairing estimates after removing the two normal derivatives
of J and P. The estimate holds at the first smallness threshold.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open Norms (timeSup leafH leafLp stripSup stripLp mixedH mixedLp magnitude multiplier)
open Low (vectorSize)
open LapseMultipliers (reciprocal)
open FirstNormal.Bulk (Estimate)
open VectorTrace.Elliptic (form_le)
open VectorTrace (regular_dP regular_prod)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def principalCost (CL : ℝ) :=
  9072 * CL ^ 3 +
  74 * CL * 56 * (64 * CL * FirstNormal.gradientCost CL + (1 + 12 * CL) * (CL + 512 * CL)) +
  58 * CL ^ 4 * LapseMultipliers.constant CL

theorem principalCost_pos {CL : ℝ} (hc : 1 ≤ CL) : 0 < principalCost CL := by
  have hc' := zero_lt_one.trans_le hc
  have hg := FirstNormal.gradientCost_one hc
  have hu := zero_lt_one.trans_le hg
  have hr := FirstNormal.Half.reciprocal_pos hc
  unfold principalCost
  positivity

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {x : Ambient} {f : Ambient → ℝ} {V : Ambient → Ambient}
  (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

include H hsmall

theorem principal_bound :
    Negative F w (principal F g w d) (ENNReal.ofReal (principalCost CL) * ENNReal.ofReal ε *
      (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)) := by
  have he := ((((Principal.scalar_terms H hsmall d).add (Principal.divergence_v H hsmall d)).sub
    (Principal.divergence_q H hsmall d)).sub (Principal.divergence_a H hsmall d)).add
      (Principal.weak_term H hsmall d)
  refine he.enlarge (le_of_eq ?_)
  have hc := zero_lt_one.trans_le H.ambient.constant
  have hg := zero_lt_one.trans_le (FirstNormal.gradientCost_one H.ambient.constant)
  have hr := FirstNormal.Half.reciprocal_pos H.ambient.constant
  unfold principalCost
  simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_add,ENNReal.ofReal_one,
    ENNReal.ofReal_pow,ENNReal.ofReal_ofNat]
  ring

end Curvature.Initial.ForcedStrip.Forcing
