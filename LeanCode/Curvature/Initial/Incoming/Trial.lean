import Curvature.Initial.Incoming.Cost
import Curvature.Initial.Incoming.Gradient

/-!
# Using only the trial bounds

Neither an improved lapse estimate nor a smaller terminal interval
is needed for the square-integrable derivative of the tangential
gradient or its incoming trace.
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

theorem M₂_da : leafSup b g f 2 δ ≤ ENNReal.ofReal (d*ε) :=
  (split (split (split (split H.low_le).1).1).1).2

theorem trial_tangent : bulk b g f 2 T ≤ ENNReal.ofReal (d*ε) :=
  (split (split H.low_le).1).2

theorem trial_shape :
    Control b g f θ (tensorEntries (Continuity.thetaExt c g f dt))
      (tensor C * ENNReal.ofReal (d^2 * ε)) := by
  rw [tensor,← ENNReal.ofReal_mul (zero_le_one.trans (FirstOrder.tensorCost_one 1 0 2 C))]
  exact theta_estimate H.toNormalizedPrefix H.high_le

theorem trial_da2 : bulk b g f 2 δ ≤ 3 * ENNReal.ofReal (d*ε) :=
  (LapseRecovery.bulk_da H.toNormalizedPrefix).trans (mul_le_mul_right (M₂_da H) _)

theorem trial_da4 : bulk b g f 4 δ ≤ 128 * ENNReal.ofReal (d*ε) :=
  grad_four H.toNormalizedPrefix ENNReal.ofReal_lt_top (M₂_da H) (trial_tangent H)

variable (hs : d^2 * ε ≤ 1)
include hs

theorem small : ENNReal.ofReal (d*ε) ≤ 1 := by
  have he : d ≤ d^2 := by nlinarith [H.size]
  exact ENNReal.ofReal_le_one.mpr ((mul_le_mul_of_nonneg_right he H.positive.le).trans hs)

theorem shape_four : bulk b g f 4 θ ≤ tensor C :=
  (trial_shape H).four.trans (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr hs))

theorem trial_Dv : bulk b g f 2 ∂v ≤ derivativeCost C * ENNReal.ofReal (d*ε) :=
  (LapseRecovery.bulk_Dv H.toNormalizedPrefix).trans
    (derivative_arithmetic (trial_tangent H) (small H hs) (shape_four H hs) (trial_da4 H))

theorem trial_Dq : bulk b g f 2 ∂q ≤ qCost C * ENNReal.ofReal (d*ε) :=
  (LapseRecovery.bulk_Dq H.toNormalizedPrefix).trans
    (q_arithmetic (trial_tangent H) (shape_four H hs) (trial_da4 H))

theorem trial_D2a : bulk b g f 2 ∂²a ≤ tangentialCost C * ENNReal.ofReal (d*ε) :=
  (LapseRecovery.bulk_D2a H.toNormalizedPrefix).trans
    (tangential_arithmetic (trial_tangent H) (shape_four H hs) (trial_da4 H))

theorem trial_vector :
    Control b g f V (fun i : FirstOrder.Tensor.Slot 1 0 1 =>
      fun w => v c g f dt w (axis (i.2.2 0)))
      (covector C * derivativeCost C * ENNReal.ofReal (d*ε)) := by
  have hh := trial_Dv H hs
  have hf : bulk b g f 2 ∂v < ⊤ := hh.trans_lt (by unfold derivativeCost tensor; finiteness)
  rw [mul_assoc]
  exact (vector_trace H.toNormalizedPrefix hf).mono (mul_le_mul_right hh _)

theorem trial_lapse :
    leafSup b g f 4 V + bulk b g f 2 ∂v + bulk b g f 2 δ + bulk b g f 4 δ +
      bulk b g f 2 ∂q + bulk b g f 2 ∂²a ≤ ENNReal.ofReal (constant C * (d*ε)) := by
  rw [ofReal_cost]
  refine le_trans ?_ (mul_le_mul_left (lapse_cost C) (ENNReal.ofReal (d*ε)))
  unfold lapseCost
  simp only [add_mul]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (trial_vector H hs).M₄ (trial_Dv H hs)) (trial_da2 H)) (trial_da4 H))
      (trial_Dq H hs)) (trial_D2a H hs)

end Curvature.Initial.Incoming
