import Curvature.Initial.ForcedStrip.Forcing.First.Products

/-!
# The order-zero forcing of the first lapse variation

First conclusion of `st:initial-angular:r-forcing`. The three source
terms are bounded separately in the mixed second norm with area.
Their sum in the actual equation is estimated at horizontal order
zero on the same closed interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (mixedH mixedLp stripLp)
open FirstNormal.Bulk (Estimate)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hs : CL*ε ≤ 1/2) (d : Direction w)

local notation "v" => F.v w g d
local notation "M" => F.M₁ w g d
local notation "Z" => F.A₁ w g d
local notation "Y" => F.firstThetaSize w g d
local notation "B" => (M + Z + Y)
local notation "δ" => ENNReal.ofReal ε

namespace First
include H hs

theorem J_mixed : mixedLp F g w 2 2 (J F g k w d) ≤ 22 * ENNReal.ofReal (CL*ε) * M :=
  (mixed_two H hs (J_two H hs d)).trans_eq (by ring)

theorem principal_mixed :
    mixedLp F g w 2 2 (principal F g w d) ≤ 464 * ENNReal.ofReal (CL*ε) * Z :=
  (mixed_two H hs (principal_two H hs d)).trans_eq (by ring)

theorem P_mixed :
    mixedLp F g w 2 2 (P F g k w d) ≤ 2 * ENNReal.ofReal (productCost CL) * δ * B :=
  (mixed_two H hs (P_two H hs d)).trans_eq (by ring)

theorem L_two : Estimate F g w 2 (F.L g w v)
    ((243 * ENNReal.ofReal CL + ENNReal.ofReal (productCost CL)) * δ * B) := by
  have ht : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hp := principal_two H hs d
  have hn : Estimate F g w 2 (-(principal F g w d)) (232 * ENNReal.ofReal (CL*ε) * Z) := by
    refine ⟨hp.continuous.neg,?_⟩
    rw [stripLp,eLpNorm_neg]
    exact hp.bound
  have hh := (hn.add (J_two H hs d) ht).add (P_two H hs d) ht
  have he : F.L g w v =ᵐ[(Continuity.dV g).restrict (F.S w)]
      fun x => -principal F g w d x + J F g k w d x + P F g k w d x :=
    (ae_restrict_mem (Volume.closed w F).measurableSet).mono fun _ hx => L_eq H d hx
  refine ⟨L_continuous H (H.inverse.regular_v H.ambient d),?_⟩
  rw [stripLp,eLpNorm_congr_ae he]
  refine hh.bound.trans ?_
  have hm : M ≤ B := le_self_add.trans le_self_add
  have hz : Z ≤ B := le_add_self.trans le_self_add
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  exact (add_le_add_left (add_le_add (mul_le_mul_right hz _) (mul_le_mul_right hm _)) _).trans_eq
    (by ring)

end First

/-- The order-zero part of the joint estimate uses only the first
threshold, before the graph estimate for second derivatives of W. -/
theorem first_bound (H : Datum τ CL ε g k F) (hε : ε ≤ FirstThresholds.first CL) (d : Direction w) :
    mixedH F w 2 0 (F.L g w (F.v w g d)) ≤ ENNReal.ofReal (First.constant CL) * ENNReal.ofReal ε *
      (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d) := by
  have hc := zero_lt_one.trans_le H.ambient.constant
  have hp := First.productCost_pos H.ambient.constant
  have hsmall := FirstThresholds.small H.ambient.constant hε
  refine (First.mixed_zero H hsmall (First.L_two H hsmall d)).trans_eq ?_
  rw [First.constant,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_add (by positivity) hp.le,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 243)]
  simp only [ENNReal.ofReal_ofNat]
  ring

end Curvature.Initial.ForcedStrip.Forcing
