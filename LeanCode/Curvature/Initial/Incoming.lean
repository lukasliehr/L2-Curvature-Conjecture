import Curvature.Initial.Incoming.Trial

/-!
# Incoming estimates on the trial prefix

First three estimates and component traces of
`st:fd067-2:incoming`. The time threshold is one.
All costs depend only on the prepared data bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g" => (rotate Q g₀)
local notation "k" => (rotate Q k₀)
local notation "f" => u.solution.f
local notation "dt" => u.solution.dt
local notation "c" => H.prefix.cap
local notation "δ" => gradLength c g f dt
local notation "θ" => thetaSize c g f dt
local notation "T" => tangentLength c g f dt
local notation "V" => vLength c g f dt
local notation "∂q" => DqLength c g f dt
local notation "∂v" => DvLength c g f dt
local notation "∂²a" => D2aLength c g f dt
include H

theorem estimates (hs : d^2 * ε ≤ 1) : Result b c d ε g k f dt (constant C) := by
  have hk := k_estimate H.toNormalizedPrefix
  have ht := trial_shape H
  have hv := trial_vector H hs
  refine ⟨?_,?_,trial_lapse H hs,?_,?_,?_⟩
  · rw [ofReal_cost]
    refine (add_le_add (add_le_add hk.M₂ hk.M₄) hk.four).trans ?_
    have hp := zero_le_one.trans (FirstOrder.tensorCost_one 1 0 2 C)
    rw [ENNReal.ofReal_mul (mul_nonneg hp (zero_le_one.trans H.constant)),ENNReal.ofReal_mul hp]
    exact le_trans (le_of_eq (by unfold tensor; ring : _ =
      3 * (tensor C * ENNReal.ofReal C) * ENNReal.ofReal ε)) (mul_le_mul_left (k_cost C) _)
  · rw [ofReal_cost]
    refine (add_le_add (add_le_add (add_le_add (add_le_add
      ht.M₂ ht.M₄) ht.two) ht.four) ht.six).trans ?_
    exact le_trans (le_of_eq (by ring : _ = 5 * tensor C * ENNReal.ofReal (d^2 * ε)))
      (mul_le_mul_left (theta_cost C) _)
  · intro s hs i j
    rw [ofReal_cost]
    exact (ht.half s hs (Slots.double i j)).trans (mul_le_mul_left (tensor_cost C) _)
  · intro s hs i
    rw [ofReal_cost]
    exact (hv.half s hs (Slots.single i)).trans (mul_le_mul_left (trace_cost C) _)
  intro s hs i j l
  rw [ofReal_cost]
  refine (metric_half H.toNormalizedPrefix s hs i j l).trans ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ FirstOrder.Metric.traceCost C by
    unfold FirstOrder.Metric.traceCost; positivity)]
  exact mul_le_mul_left (metric_cost C) _

end Curvature.Initial.Incoming
