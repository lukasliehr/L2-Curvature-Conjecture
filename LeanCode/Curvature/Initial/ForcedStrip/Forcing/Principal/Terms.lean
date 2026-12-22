import Curvature.Initial.ForcedStrip.Forcing.Principal.Weighted
import Curvature.Initial.ForcedStrip.Forcing.Principal.Strong
import Curvature.Initial.ForcedStrip.Forcing.Principal.Flux

/-!
# Negative norm estimates for the five principal terms

For `st:initial-angular:r-forcing`, the three weighted divergences
are estimated separately. The pairing with the derivative of r
uses positive and negative half-order inputs.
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

namespace Principal

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {x : Ambient} {f : Ambient → ℝ} {V : Ambient → Ambient}
  (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "a" => F.a g w
local notation "p" => F.dP g w (F.a g w)
local notation "v" => F.v w g d
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "E" => F.laplaceP g w (F.a g w)
local notation "θ" => F.thetaArray g w
local notation "L₂" => reciprocal F g w 2
local notation "L₃" => reciprocal F g w 3
local notation "X" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal CL
local notation "A₀" => ENNReal.ofReal (CL*ε)
local notation "S" => F.S w

local notation "G₀" => ENNReal.ofReal (FirstNormal.gradientCost CL)
local notation "K₀" => ENNReal.ofReal (LapseMultipliers.constant CL)

include H hsmall

theorem scalar_terms :
    Negative F w (strong F g w d) (9072 * C^3 * δ * X) := by
  have he := MixedEstimate.product_strip H hsmall (low_continuous H w) (low_bound H w)
    (high_two H hsmall d)
  have hc := strong_smooth H d
  refine ⟨hc.continuousOn,(MixedEstimate.negative H
    (MixedEstimate.mono H he hc.continuousOn (fun _ hx => strong_point H hsmall d hx)) hc).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  ring

theorem divergence_v :
    Negative F w (fun x => L₂ x * F.divP g w (flux F g w v) x)
      (74 * C * 56 * (64 * C * G₀ * δ * X)) := by
  exact weighted_divergence H hsmall (LapseMultipliers.regular H w 2)
    (lapse_cost H hsmall w (by decide : 2 ∈ Icc (1:ℕ) 3))
    (flux_regular H (H.inverse.regular_v H.ambient d)) (fun _ hx => flux_tangent H hx v)
    (flux_v H hsmall d)

omit hsmall in
private theorem power_v_regular (j : ℕ) :
    Regular S (reciprocal F g w j * v) :=
  (regular_prod (LapseMultipliers.regular H w j) (H.inverse.regular_v H.ambient d)).post
    (φ := fun z => z.1 * z.2) (by fun_prop)

theorem divergence_q :
    Negative F w (fun x => (L₂ x * v x) * F.divP g w (F.dP g w q) x)
      (74 * C * (56*(1+12*C)*X) * A₀) :=
  weighted_divergence H hsmall (power_v_regular H d 2)
    (power_v_cost H hsmall d (by decide : 2 ∈ Icc (1:ℕ) 3))
    (regular_dP H ((H.inverse.joint_q H.ambient).restrict w))
    (fun _ hx => F.dP_tangent H.ambient.data.positive w H.inverse hx q) (First.dq_two H w)

theorem divergence_a :
    Negative F w (fun x => (L₃ x * v x) * F.divP g w (flux F g w a) x)
      (74 * C * (56*(1+12*C)*X) * (512 * C * δ)) :=
  weighted_divergence H hsmall (power_v_regular H d 3)
    (power_v_cost H hsmall d (by decide : 3 ∈ Icc (1:ℕ) 3))
    (flux_regular H ((H.inverse.joint_a H.ambient).restrict w)) (fun _ hx => flux_tangent H hx a)
    (flux_a H hsmall w)

theorem weak_term :
    Negative F w (fun x => 2 * weak F g w d x) (58 * C^4 * K₀ * δ * X) := by
  have hp := (H.inverse.joint_dP_a H.ambient).restrict w
  have hr := regular_dP H (H.inverse.regular_r H.ambient d)
  have hg := ((((H.ambient.joint_form F).restrict w).apply hp).apply hr).smooth.continuousOn
  have hi := (LapseMultipliers.regular H w 2).smooth.continuousOn
  have he : Negative F w (weak F g w d) (C * (K₀ * (29*C^2*δ)) * (C * F.A₁ w g d)) :=
    ⟨hi.mul hg,commutator_weak H hsmall d⟩
  have hv : F.A₁ w g d ≤ X := le_add_self.trans le_self_add
  refine (he.scale 2).enlarge ?_
  rw [← ofReal_norm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  exact (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hv _) _) _).trans_eq (by ring)

end Principal
end Curvature.Initial.ForcedStrip.Forcing
