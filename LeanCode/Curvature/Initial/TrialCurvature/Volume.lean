import Curvature.Initial.TrialCurvature.Volume.Lower

/-!
# Volume bounds for the trial curvature source

Lemma `st:fd067-2:curvature`. The plane estimate is expressed
in graph product measure. The Gauss source is estimated directly
in geometric volume. The constants depend only on C.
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

open Volume (lowerCost)

def forcingCost (C : ℝ) :=
  1 + 8 * |C| + 64 * (√2 * |C|) + 16 * IncomingAll.constant C + (lowerCost C)^2

def gaussCost (C : ℝ) := 1 + |C| + (IncomingAll.constant C)^2

theorem forcingCost_one (C : ℝ) : 1 ≤ forcingCost C := by
  have hh := IncomingAll.constant_one C
  have hp := Real.sqrt_nonneg 2
  unfold forcingCost
  nlinarith [abs_nonneg C,sq_nonneg (lowerCost C)]

theorem gaussCost_one (C : ℝ) : 1 ≤ gaussCost C := by
  unfold gaussCost
  linarith [abs_nonneg C,sq_nonneg (IncomingAll.constant C)]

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

theorem forcing_bound (hs : d^2 * ε ≤ 1) :
    eLpNorm (forcing cp G K F Dt) 2 μB ≤ ENNReal.ofReal (forcingCost C * ((d + d^4*ε) * ε)) := by
  have hc := zero_lt_one.trans_le H.constant
  have hd := H.size
  have he := H.positive
  have ha := zero_lt_one.trans_le (IncomingAll.constant_one C)
  have ht := ((((Volume.curvature_two H).add (Volume.second_two H)).add
    (Volume.lapse_two H hs)).add (Volume.hessian_two H hs)).add (Volume.lower_four H hs).square
  refine ht.bound.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold forcingCost
  rw [abs_of_pos hc]
  have h₁ : ε ≤ (d + d^4*ε)*ε := le_mul_of_one_le_left he.le
    (one_le_two.trans (hd.trans (le_add_of_nonneg_right (by positivity))))
  have h₂ : d * ε ≤ (d + d^4*ε)*ε :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he.le
  have h₃ : (d^2 * ε)^2 ≤ (d + d^4*ε)*ε := by
    nlinarith [show 0 ≤ d*ε from mul_nonneg (by linarith) he.le]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ √2 * C),
    mul_le_mul_of_nonneg_left h₂ ha.le,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg (lowerCost C)),he,h₁]

theorem gauss_bound (hs : d^2 * ε ≤ 1) :
    bulk b G F 2 (gaussSource cp G F Dt) ≤
      ENNReal.ofReal (gaussCost C * ((1+d^4*ε)*ε)) := by
  have hi := IncomingAll.estimates H hs
  have ht := LapseRecovery.theta_continuous H.toNormalizedPrefix
  have hr := NormalLapseEstimate.ricci_continuous
    (Local.of_radius H.toNormalizedPrefix.rotated.local_data.toData)
  have hr' := hr.comp_continuousOn H.toNormalizedPrefix.measures.smooth_graph.continuousOn
  have hR : bulk b G F 2 (ricciLength G ∘ Φ F) ≤ ENNReal.ofReal (C * ε) := by
    rw [PrefixTilt.bulk_pull H.prefix («F» := ricciLength G ∘ Φ F) (V := ricciLength G) (fun _ _ => rfl)]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((le_self_add.trans le_self_add).trans H.toNormalizedPrefix.rotated.geometric)
  have hc := zero_lt_one.trans_le H.constant
  have he := H.positive
  have ha := zero_lt_one.trans_le (IncomingAll.constant_one C)
  have hθ := (LapseRecovery.Bulk.product H.prefix G ht ht).trans
    (mul_le_mul' hi.spatial.theta4 hi.spatial.theta4)
  unfold gaussSource
  simp only [pow_two]
  refine (LapseRecovery.Bulk.add H.prefix G hr' (ht.mul ht)).trans
    ((add_le_add hR hθ).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold gaussCost
  rw [abs_of_pos hc]
  have hx : ε ≤ (1+d^4*ε)*ε :=
    le_mul_of_one_le_left he.le (le_add_of_nonneg_right (by positivity))
  linarith only [he,hx,mul_le_mul_of_nonneg_left hx hc.le,
    mul_nonneg (sq_nonneg A) he.le]

end Curvature.Initial.TrialCurvature
