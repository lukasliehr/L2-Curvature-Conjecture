import Curvature.Initial.ForcedStrip.SecondLapse.Source.Cost
import Curvature.Initial.ForcedStrip.SecondLapse.Source.Hessian
import Curvature.Initial.ForcedStrip.SecondLapse.Source.Mixed

/-!
# Negative half-order bound for the geometric second variation

Lemma 49.25 (`st:initial-angular:second-A`), step 3. The four
terms are now in one horizontal space. The resulting constant
depends only on the fixed strip parameter and first-order constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (ricciLength)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup)
open Low (vectorSize kArray)
open Forcing (MixedEstimate)
open FirstNormal.Bulk (Estimate W_continuous p_continuous theta_continuous full_tensor regular_k)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {d : Direction w} (H : Datum τ CL ε g k F) (hs : CL*ε ≤ 1/2)
    (hfirst : First.Output F g w d ε C₁) (hM : Size F g w d M)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "T" => F.T₁ w g d
local notation "T₂" => F.T₂ w g d
local notation "θ" => F.thetaArray g w
local notation "L" => ENNReal.ofReal CL
local notation "C" => ENNReal.ofReal C₁
local notation "δ" => ENNReal.ofReal ε
local notation "m" => ENNReal.ofReal M
local notation "A" => ENNReal.ofReal (CL * ε)
local notation "D" => (C * δ)
local notation "B" => ((C^2 + 1) * m)

include H hs hfirst hM in
theorem source_bound :
    Half F w (source F g k w d)
      (ENNReal.ofReal (sourceCost CL C₁) * δ * m) := by
  have hh := (((Source.square_bound H hs hfirst).add
    (Source.interaction_bound H hs hM)).add
    (Source.normalK_bound H hs hfirst hM)).add (Source.curvature_bound H hs hfirst hM)
  refine hh.enlarge ?_
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  refine (Source.collect L C δ m (ENNReal.ofReal_le_one.mpr H.ambient.unit) hM.one).trans ?_
  refine mul_le_mul_left (mul_le_mul_left ?_ _) _
  rw [sourceCost,ENNReal.ofReal_add (zero_le_one.trans H.ambient.constant)
    ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (Source.coefficient_finite CL C₁).ne]
  exact le_add_self

end Curvature.Initial.ForcedStrip.SecondLapse
