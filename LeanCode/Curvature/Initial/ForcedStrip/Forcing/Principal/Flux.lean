import Curvature.Initial.ForcedStrip.Forcing.Principal.Basic

/-!
# Flux norms for the principal forcing

The scalar commutator contributes A d_Pv, and expansion of NE
contributes A d_Pa. For `st:initial-angular:r-forcing` place
both factors in the fourth strip norm before applying the weighted
divergence estimate.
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

include H hsmall

theorem flux_two {A : ℝ≥0∞} (hf : Regular S f)
    (hu : Estimate F g w 4 (vectorSize g (F.dP g w f)) A) :
    Estimate F g w 2 (vectorSize g (flux F g w f)) (64 * A₀ * A) := by
  have he := ((FirstNormal.Bulk.theta_four H hsmall w).product hu).scale 8
  refine ⟨LapseMultipliers.size_continuous H (flux_regular H hf).smooth.continuousOn,
    le_trans (he.compare (fun _ _ => Real.sqrt_nonneg _) ?_) ?_⟩
  · intro y hy
    have ha : a y ≤ 3/2 := by linarith [(abs_le.mp (Volume.lapse_bound H w y hy)).2]
    simpa only [Nat.cast_ofNat,mul_assoc] using flux_length H hy ha f
  · norm_num only [Nat.cast_ofNat]
    exact le_of_eq (by ring)

theorem flux_v :
    Estimate F g w 2 (vectorSize g (flux F g w v))
      (64 * C * ENNReal.ofReal (FirstNormal.gradientCost CL) * δ * X) := by
  have hv := H.inverse.regular_v H.ambient d
  have he := flux_two H hsmall hv
    ⟨FirstNormal.gradient_continuous H hv,FirstNormal.gradient_four H hsmall d⟩
  refine ⟨he.continuous,he.bound.trans ?_⟩
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  have hu : F.A₁ w g d ≤ X := le_add_self.trans le_self_add
  exact (mul_le_mul_right (mul_le_mul_right hu _) _).trans_eq (by ring)

theorem flux_a (w : Sphere) :
    Estimate F g w 2 (vectorSize g (flux F g w (F.a g w))) (512 * C * δ) := by
  have he := flux_two H hsmall ((H.inverse.joint_a H.ambient).restrict w) (First.p_four H hsmall w)
  have hl : A₀ ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  refine ⟨he.continuous,he.bound.trans ?_⟩
  refine (mul_le_mul_right (mul_le_mul_right hl _) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
  ring

end Principal
end Curvature.Initial.ForcedStrip.Forcing
