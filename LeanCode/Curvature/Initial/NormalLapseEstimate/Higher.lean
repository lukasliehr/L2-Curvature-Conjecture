import Curvature.Initial.NormalLapseEstimate.Fields

/-!
# L² factors in the differentiated scalar source

Use the ambient graph derivative of the lapse one-form. Its
tangential restriction already controls the intrinsic Hessian.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NormalLapseEstimate
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength ricciLength Na)
open SpatialBounds (vLength DqLength D2aLength thetaSize partialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


def highCost (C : ℝ) := 5 * sizeCost C + 3 * sizeCost C ^ 2

theorem highCost_nonneg (C : ℝ) : 0 ≤ highCost C :=
  add_nonneg (mul_nonneg (by norm_num) (sizeCost_nonneg C))
    (mul_nonneg (by norm_num) (sq_nonneg _))

open FirstOrder (product)
open LapseBridge (chart)
open SpatialBounds (DvLength)
variable {C CD ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "k'" => rotate Q k₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

local notation "θ" => thetaSize c' g' f' dt'
local notation "V" => vLength c' g' f' dt'
local notation "κ" => tensorLength g' k' ∘ Φ f'
local notation "δ" => gradLength c' g' f' dt'
local notation "∂V" => DvLength c' g' f' dt'
local notation "∂q" => DqLength c' g' f' dt'
local notation "∂θ" => thetaLength c' g' f' dt'
local notation "R" => R₀ g' k' f'
local notation "ω" => W c' g' f' dt'
local notation "η" => d^2 * ε
local notation "P" => sizeCost C

include H

theorem theta_derivative_two : Two b ∂θ (P * η) := by
  have hc := (PrefixTilt.derivative_decay (chart H) H.prefix).choose_spec.cont
  exact (graph_estimate H (p := 2) (by norm_num) hc (eta_nonneg H) H.high_le).enlarge
    (mul_le_mul_of_nonneg_right (sizeCost_le C).1 (eta_nonneg H))

theorem trial_estimate {v : Label → ℝ} {p : ℝ≥0∞}
    (hv : ContinuousOn v (box b)) (hp : 1 ≤ p)
    (hh : bulk b g' f' p v ≤ ENNReal.ofReal (Incoming.constant C * (d*ε))) :
    Estimate (product b) p v (P * η) := by
  have h := mul_nonneg (zero_le_one.trans (one_d H)) H.positive.le
  exact (graph_estimate H hp hv (mul_nonneg (zero_le_one.trans (Incoming.constant_one C)) h)
    hh).enlarge (size_scale C h (d_eta H))

variable (hsmall : d^2 * ε ≤ 1)
include hsmall

theorem v_two : Two b V (P * η) := by
  refine (trial_estimate H (LapseRecovery.grad_continuous H.toNormalizedPrefix) (by norm_num)
    (Incoming.estimates H hsmall).da2).dominated
    ((LapseRecovery.v_continuous (chart H) H.prefix).aestronglyMeasurable
      (GraphMeasures.measurable_box b)) ?_
  filter_upwards [ae_restrict_mem (GraphMeasures.measurable_box b)] with w hw
  rw [abs_of_nonneg (show 0 ≤ V w from Real.sqrt_nonneg _)]
  exact LapseRecovery.v_le H.toNormalizedPrefix hw

theorem Dq_two : Two b ∂q (P * η) :=
  trial_estimate H (LapseRecovery.Dq_continuous (chart H) H.prefix) (by norm_num)
    (Incoming.estimates H hsmall).Dq2

theorem Dv_two : Two b ∂V (P * η) :=
  trial_estimate H (LapseRecovery.Dv_continuous (chart H) H.prefix (speed_eq H)).1 (by norm_num)
    (Incoming.estimates H hsmall).Dv2

theorem da_four : Estimate (product b) 4 δ (P * η) :=
  trial_estimate H (LapseRecovery.grad_continuous H.toNormalizedPrefix) (by norm_num)
    (Incoming.estimates H hsmall).da4

theorem theta_four : Estimate (product b) 4 θ (P * η) :=
  (graph_estimate H (p := 4) (by norm_num) (LapseRecovery.theta_continuous H.toNormalizedPrefix)
    (mul_nonneg (zero_le_one.trans (Incoming.constant_one C)) (eta_nonneg H))
    (Incoming.estimates H hsmall).theta4).enlarge (size_scale C (eta_nonneg H) le_rfl)

theorem k_four : Estimate (product b) 4 κ (P * η) :=
  (graph_estimate H (p := 4) (by norm_num) (tensor_cont H)
    (mul_nonneg (zero_le_one.trans (Incoming.constant_one C)) H.positive.le)
    (Incoming.estimates H hsmall).k4).enlarge (size_scale C H.positive.le (eps_eta H))

theorem high_two : Two b (high c' g' k' f' dt') (highCost C * η) := by
  have hR := (ambient_two H).enlarge
    (mul_le_mul_of_nonneg_left (eps_eta H) (sizeCost_nonneg C))
  have hs := (((theta_four H hsmall).square.add (da_four H hsmall).square).add
    (k_four H hsmall).square)
  refine ((((((Dv_two H hsmall).scale (by norm_num : (0:ℝ) ≤ 2)).add
    (Dq_two H hsmall)).add (theta_derivative_two H)).add hR).add hs).enlarge ?_
  have hsq : (P * η)^2 ≤ P^2 * η := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_left (eta_nonneg H) hsmall) (sq_nonneg _)
  unfold highCost
  linarith only [hsq]

end Curvature.Initial.NormalLapseEstimate
