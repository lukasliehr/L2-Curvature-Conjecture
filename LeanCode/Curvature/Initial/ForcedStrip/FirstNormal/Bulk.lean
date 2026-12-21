import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Combine
import Curvature.Initial.ForcedStrip.FirstNormal.Half

/-!
# Input to the vector trace estimate for the first angular normal

Lemma 49.22 (`st:initial-angular:W-bounds`). The graph estimate is
applied only after bounding its data norm. The constant here is
uniform over the strip data, direction, and unit tangent vector.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal

open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (mixedH)

def KCost (CL : ℝ) :=
  Bulk.totalCost CL (gradientCost CL) (derivativeCost CL) (halfCost CL)

theorem KCost_one {CL : ℝ} (hc : 1 ≤ CL) : 1 ≤ KCost CL :=
  Bulk.totalCost_one (zero_le_one.trans hc) (zero_le_one.trans (gradientCost_one hc))
    (derivativeCost_pos CL hc).le (halfCost_nonneg hc)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
include H hsmall

theorem K_bound :
    VectorTrace.K F g w (F.W w g d) (F.T₁ w g d) (B F g w d) d.e ε ≤
      ENNReal.ofReal (KCost CL) * (mixedH F w 2 2 (F.v w g d) +
        ENNReal.ofReal ε * (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)) :=
  Bulk.data_bound H hsmall d (derivativeCost_pos CL H.ambient.constant).le
    (halfCost_nonneg H.ambient.constant) (derivative_four_coarse H hsmall d)
    (normal_half H hsmall d)

theorem K_finite :
    VectorTrace.K F g w (F.W w g d) (F.T₁ w g d) (B F g w d) d.e ε < ⊤ := by
  obtain ⟨hl,ht,hm,_⟩ := H.closure_finite d
  have hv := (A₁_two F g d).trans_lt hl
  exact (K_bound H hsmall d).trans_lt (by finiteness)

end Curvature.Initial.ForcedStrip.FirstNormal
