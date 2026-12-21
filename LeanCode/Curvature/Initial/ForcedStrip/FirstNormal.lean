import Curvature.Initial.ForcedStrip.FirstNormal.Bulk
import Curvature.Initial.ForcedStrip.FirstThresholds

/-!
# Derivative bounds for the first angular normal

Lemma 49.22 (`st:initial-angular:W-bounds`). Only the final graph
estimate requires the smaller of the two thresholds. The strong
half-order bound is first proved for the actual normal derivative,
then inserted into the data norm of the graph theorem.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field)
open Phase (coordinate)
open Norms (timeSup leafLp stripLp stripSup multiplier mixedH mixedComponents horizontal)
open Low (vectorSize)
open FirstThresholds (first joint small)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

def constant (CL : ℝ) :=
  derivativeCost CL + (VectorTrace.constant CL * KCost CL + halfCost CL)

variable {CL ε : ℝ} {τ : Types} {g k : Field} {F : Phase} {w : Sphere}

theorem constant_pos (hc : 1 ≤ CL) : 0 < constant CL :=
  add_pos (derivativeCost_pos CL hc) (add_pos
    (mul_pos (zero_lt_one.trans_le (VectorTrace.constants hc).2)
      (zero_lt_one.trans_le (KCost_one hc))) (halfCost_pos hc))

theorem derivativeCost_le (hc : 1 ≤ CL) : derivativeCost CL ≤ constant CL :=
  le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (zero_le_one.trans (VectorTrace.constants hc).2) (zero_le_one.trans (KCost_one hc)))
    (halfCost_nonneg hc))

variable (H : Datum τ CL ε g k F) (hfirst : ε ≤ first CL) (hε : ε ≤ joint CL) (d : Direction w)

local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "Y" => F.vectorDLength g w W
local notation "a₀" => F.A₁ w g d
local notation "t₀" => F.firstThetaSize w g d
local notation "m₀" => F.M₁ w g d
local notation "X" => (mixedH F w 2 2 (F.v w g d) + ENNReal.ofReal ε * (m₀ + a₀ + t₀))
local notation "Z" => (ENNReal.ofReal (constant CL) * (t₀ + a₀ + ENNReal.ofReal ε * m₀))

def jointSize (F : Phase) (g : Field) (w : Sphere) (d : Direction w) :=
  VectorTrace.resultSize F g w (F.W w g d) (F.T₁ w g d) d.e +
    mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w (F.W w g d)))

include H

include hfirst in
theorem derivative :
    timeSup (fun s => leafLp F g w s 2 Y) + stripLp F g w 2 Y + stripLp F g w 4 Y +
      stripLp F g w 2 (vectorSize g (F.vectorN g w W)) ≤ Z ∧
    multiplier F g w (vectorSize g W) (F.vectorPLength g w W) ≤ m₀ + Z := by
  have hh := small H.ambient.constant hfirst
  have hb := ENNReal.ofReal_le_ofReal (derivativeCost_le H.ambient.constant)
  exact ⟨(derivative_bounds H hh d).trans (mul_le_mul_left hb _),
    (multiplier_bound H hh d).trans (add_le_add le_rfl (mul_le_mul_left hb _))⟩

include hε

theorem joint_bound :
    jointSize F g w d ≤ ENNReal.ofReal (constant CL) * X := by
  have hc := H.ambient.constant
  have hs := small hc (le_min_iff.mp hε).1
  have he := FirstThresholds.graph H hε (fields H d (K_finite H hs d))
  refine (add_le_add (he.trans (mul_le_mul_right (K_bound H hs d) _))
    (normal_half H hs d)).trans ?_
  rw [← mul_assoc,← add_mul,← ENNReal.ofReal_mul (zero_le_one.trans (VectorTrace.constants hc).2),
    ← ENNReal.ofReal_add (mul_nonneg (zero_le_one.trans (VectorTrace.constants hc).2)
      (zero_le_one.trans (KCost_one hc))) (halfCost_nonneg hc)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left (derivativeCost_pos CL hc).le)) _

theorem tangent_bound :
    stripLp F g w 2 (F.tensorPLength g w T) ≤ ENNReal.ofReal (constant CL) * X := by
  refine le_trans ?_ (joint_bound H hε d)
  unfold jointSize VectorTrace.resultSize
  exact le_self_add.trans <| le_self_add.trans <| le_self_add.trans <|
    le_self_add.trans le_self_add

end Curvature.Initial.ForcedStrip.FirstNormal
