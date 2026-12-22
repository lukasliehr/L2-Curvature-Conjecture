import Curvature.Initial.TrialCurvature.Volume.Term

/-!
# Fourth norms of the five lower-order terms

The lapse gradient has the smaller d ε size. We enlarge to the
common d² ε scale only before squaring the sum.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box bulk gradLength tensorLength derivativeLength ricciLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open FirstOrder.Metric (metricCost metricCost_nonneg)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


namespace Volume

def lowerCost (C : ℝ) := 25 * IncomingAll.constant C + 64 * metricCost C

theorem lowerCost_nonneg (C : ℝ) : 0 ≤ lowerCost C := by
  unfold lowerCost
  have := metricCost_nonneg C
  linarith [IncomingAll.constant_one C]

variable {C ε b d : ℝ} {g k : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
    (H : TrialPrefix C ε g k Q u b d)
local notation "G" => rotate Q g
local notation "K" => rotate Q k
local notation "F" => u.solution.f
local notation "Dt" => u.solution.dt
local notation "cp" => H.prefix.cap
local notation "θ" => thetaSize cp G F Dt
local notation "da" => gradLength cp G F Dt
local notation "dda" => D2aLength cp G F Dt
local notation "μB" => volume.restrict (box b)

local notation "A" => IncomingAll.constant C

include H

theorem metric_four : Term b 4 (partialLength G ∘ Φ F) (64 * metricCost C * ε) := by
  have hm := H.toNormalizedPrefix.measures
  have hg := PrefixTilt.partial_continuous hm.metric
  have he := H.positive
  have hp := metricCost_nonneg C
  obtain ⟨_,_,ht⟩ := PrefixTilt.metric_data H.toNormalizedPrefix
  refine ⟨hg.comp_continuousOn hm.smooth_graph.continuousOn,by positivity,?_⟩
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul hp]
  exact (FirstOrder.product_full hm hg (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans
    (mul_le_mul_right (le_self_add.trans (le_self_add.trans ht)) _)

theorem second_two : Term b 2 (secondPartialLength G ∘ Φ F) (64 * (√2 * C) * ε) := by
  have hm := H.toNormalizedPrefix.measures
  have hg := second_continuous hm.metric
  have he := H.positive
  have hc := zero_lt_one.trans_le H.constant
  refine ⟨hg.comp_continuousOn hm.smooth_graph.continuousOn,by positivity,?_⟩
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64),ENNReal.ofReal_ofNat]
  exact (FirstOrder.product_full hm hg (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (mul_le_mul_right (le_add_self.trans H.toNormalizedPrefix.derivative_bound) _)

theorem curvature_two :
    Term b 2 (fun w => ricciLength G (Φ F w) + derivativeLength G K (Φ F w))
      (8 * C * ε) := by
  have he := H.positive
  have hc := zero_lt_one.trans_le H.constant
  rw [show (fun w => ricciLength G (Φ F w) + derivativeLength G K (Φ F w)) =
    NormalLapseEstimate.R₀ G K F from funext fun _ => add_comm ..]
  exact ⟨NormalLapseEstimate.R₀_continuous H.toNormalizedPrefix,by positivity,
    NormalLapseEstimate.R₀_two H.toNormalizedPrefix⟩

variable (hs : d^2 * ε ≤ 1)
include hs

theorem lower_four : Term b 4 (lowerOrder cp G K F Dt) (lowerCost C * (d^2 * ε)) := by
  have hm := H.toNormalizedPrefix.measures
  have hi := IncomingAll.estimates H hs
  have he := H.positive
  have hd : 1 ≤ d := one_le_two.trans H.size
  have hA := zero_lt_one.trans_le (IncomingAll.constant_one C)
  have hc : 0 < d := zero_lt_one.trans_le hd
  have ht := Term.bulk_term hm H.prefix (by norm_num : (1:ℝ≥0∞) ≤ 4)
    (LapseRecovery.theta_continuous H.toNormalizedPrefix) (by positivity) hi.spatial.theta4
  have hk := Term.bulk_term hm H.prefix (by norm_num : (1:ℝ≥0∞) ≤ 4)
    (tensor_continuous H) (by positivity) hi.spatial.k4
  have ha := Term.bulk_term hm H.prefix (by norm_num : (1:ℝ≥0∞) ≤ 4)
    (LapseRecovery.grad_continuous H.toNormalizedPrefix) (by positivity) hi.spatial.da4
  have hu : Term b 4 (IncomingCoefficients.change G F) (A * (d^2 * ε)) :=
    ⟨change_continuous H,by positivity,hi.coefficients.gradient⟩
  refine ((((ht.add (metric_four H)).add hk).add ha).add hu).enlarge ?_
  have hl := metricCost_nonneg C
  have hx : ε ≤ d^2 * ε := le_mul_of_one_le_left he.le (one_le_pow₀ hd)
  have hy : d*ε ≤ d^2*ε := mul_le_mul_of_nonneg_right (by nlinarith) he.le
  unfold lowerCost
  linarith only [mul_le_mul_of_nonneg_left hx hA.le,
    mul_le_mul_of_nonneg_left hy hA.le,mul_le_mul_of_nonneg_left hx hl]

theorem lapse_two : Term b 2 da (8 * (A * (d * ε))) := by
  have he := H.positive
  have hc := zero_lt_one.trans_le (IncomingAll.constant_one C)
  have hd := (by norm_num : (0:ℝ) < 2).trans_le H.size
  exact Term.bulk_term H.toNormalizedPrefix.measures H.prefix (by norm_num)
    (LapseRecovery.grad_continuous H.toNormalizedPrefix) (by positivity)
    (IncomingAll.estimates H hs).spatial.da2

theorem hessian_two : Term b 2 dda (8 * (A * (d * ε))) := by
  have he := H.positive
  have hc := zero_lt_one.trans_le (IncomingAll.constant_one C)
  have hd := (by norm_num : (0:ℝ) < 2).trans_le H.size
  exact Term.bulk_term H.toNormalizedPrefix.measures H.prefix (by norm_num)
    (hessian_continuous H) (by positivity) (IncomingAll.estimates H hs).spatial.D2a2

end Volume

end Curvature.Initial.TrialCurvature
