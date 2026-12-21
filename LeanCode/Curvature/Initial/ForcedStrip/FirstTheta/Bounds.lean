import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Continuity
import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Cost
import Curvature.Initial.ForcedStrip.FirstTheta.Bounds.Curvature

/-!
# Integrated errors in the first variation of the second form

For `st:initial-angular:first-T`, combine the estimates for the
lapse variations with the low fields in the projected Riccati
equation. The tangential derivative of the angular second form
enters only in the last estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta
open Angular (Sphere)
open Parabolic.Graph (Field)
open Norms (stripLp stripSup mixedH)
open FirstNormal.Bulk (Estimate W_continuous theta_derivative dN_four)
open Bounds (gradient_derivative ricci gradient_four theta_four q_theta_four variation_four)
open FirstNormal (derivativeCost)

theorem variation_derivatives {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w) :
    stripLp F g w 2 (Low.vectorSize g (F.dP g w (F.v w g d))) +
      stripLp F g w 2 (F.hessianLength g w (F.v w g d)) ≤
      ENNReal.ofReal (FirstNormal.gradientCost CL + 2 * CL) *
        mixedH F w 2 2 (F.v w g d) := by
  have hc := zero_lt_one.trans_le H.ambient.constant
  have hp := zero_le_one.trans (FirstNormal.gradientCost_one H.ambient.constant)
  rw [ENNReal.ofReal_add hp (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat,add_mul]
  exact add_le_add (FirstNormal.gradient_mixed_two H hsmall d) (hessian_v H hsmall d).bound


variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "L" => ENNReal.ofReal CL
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "v" => F.v w g d
local notation "X" => mixedH F w 2 2 v
local notation "M" => F.M₁ w g d
local notation "A" => F.A₁ w g d
local notation "T" => F.firstThetaSize w g d
local notation "B" => (M + A + T)
local notation "Y" => (X + ENNReal.ofReal ε * B)

include H hsmall

theorem tangentCost_bound :
    Estimate F g w 2 (tangentCost F g w d)
      (2*L*X + A*(29*Z) + 16*Z*(8*(L^2*T)) + M*(Z + Z + Z + 16*Z*(8*Z))) := by
  have hv : ContinuousOn (fun x => |v x|) (F.S w) :=
    (H.inverse.regular_v H.ambient d).smooth.continuousOn.abs
  have hs : stripSup F w (fun x => |v x|) ≤ A := by
    have hh : stripSup F w v ≤ A :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
    simpa only [stripSup,← Real.norm_eq_abs,enorm_norm] using hh
  have hh := (hessian_a H hsmall w).left hv
  have ha : Estimate F g w 2 (fun x => |v x| * F.hessianLength g w (F.a g w) x) (A*(29*Z)) :=
    ⟨hh.continuous,hh.bound.trans (mul_le_mul_left hs _)⟩
  have ht := (q_theta_four H hsmall w).product (variation_four H hsmall w d)
  have hg := (gradient_four H hsmall w).product (theta_four H hsmall w)
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have he := (((theta_derivative H w).add (ricci H w) hp).add (gradient_derivative H w) hp).add hg hp
  exact (((hessian_v H hsmall d).add ha hp).add ht hp).add (he.left (W_continuous H d)) hp

theorem majorant_bound {C : ℝ} (hC : 0 ≤ C)
    (hT : stripLp F g w 2 (F.tensorPLength g w (F.T₁ w g d)) ≤ ENNReal.ofReal C * Y) :
    stripLp F g w 2 (majorant F g w d) ≤ ENNReal.ofReal (majorantCost CL C) * Y := by
  have ht : Estimate F g w 2 (F.tensorPLength g w (F.T₁ w g d)) (ENNReal.ofReal C * Y) :=
    ⟨VectorTrace.tensorP_continuous H (H.inverse.regular_T₁ H.ambient d),hT⟩
  have hw : Estimate F g w 4 (F.vectorDLength g w (F.W w g d))
      (ENNReal.ofReal (derivativeCost CL) * B) :=
    ⟨LapseMultipliers.full_continuous H (H.inverse.regular_W H.ambient d),
      FirstNormal.derivative_four_coarse H hsmall d⟩
  have h₁ := (theta_four H hsmall w).product hw
  have h₂ := (variation_four H hsmall w d).product (dN_four H w)
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  exact (((ht.add (tangentCost_bound H hsmall d) hp).add h₁ hp).add h₂ hp).bound.trans
    (Bounds.cost_bound H.ambient.constant hC hsmall X M A T)

end Curvature.Initial.ForcedStrip.FirstTheta
