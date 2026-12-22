import Curvature.Initial.ForcedStrip.Forcing.Weak.Shape

/-!
# Scalar coefficients accompanying Nq

Lemma 49.16 (`st:initial-angular:r-forcing`). Use H₁ = −v + 2k(N,W)
and the actual contraction in the fixed ambient metric. The essential
upper bound on the order-one norm of v suffices here.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (leafH mixedH timeMeasure timeLp)
open RicciCoordinates (form)
open FirstNormal.Half (sizeV first_finite)
open LapseMultipliers (reciprocal)

namespace Weak

def heightCost (CL : ℝ) :=
  ENNReal.ofReal CL * ENNReal.ofReal (FirstNormal.multiplierCost CL) * (29 * ENNReal.ofReal CL ^ 2)

def coefficientCost (CL : ℝ) :=
  (raisedCost CL + heightCost CL) + (2 * pairedCost CL + 1)

theorem coefficientCost_finite (CL : ℝ) : coefficientCost CL < ⊤ := by
  unfold coefficientCost pairedCost raisedCost heightCost
  finiteness

variable {F : Phase} {w : Sphere} {τ : Types} {CL ε s : ℝ} {g k : Field}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "C" => ENNReal.ofReal CL
local notation "B" => (F.M₁ w g d + F.A₁ w g d + F.firstThetaSize w g d)
local notation "v" => F.v w g d
local notation "A" => coefficientCost CL

theorem paired_le (CL : ℝ) : pairedCost CL ≤ coefficientCost CL := by
  rw [coefficientCost,two_mul]
  exact le_self_add.trans (le_self_add.trans le_add_self)

include H

theorem v_half : ∀ᵐ s ∂timeMeasure, leafH F w s (1/2) v ≤ B := by
  have hm := FirstNormal.A₁_one F g d
  rw [mixedH,timeLp,if_pos (Measurable.scalar_ae (H.inverse.regular_v H.ambient d) 1),
    eLpNorm_exponent_top] at hm
  filter_upwards [enorm_ae_le_eLpNormEssSup (fun s => leafH F w s 1 v) timeMeasure] with s hs
  rw [enorm_eq_self] at hs
  exact (Norms.lower_le (by norm_num : (1:ℝ)/2 ≤ 1) _).trans
    (hs.trans (hm.trans (le_add_self.trans le_self_add)))

include hsmall

theorem trace_half : ∀ᵐ s ∂timeMeasure, leafH F w s (1/2) (F.H₁ w g d) ≤ A * B := by
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    v_half H d] with s hs hv
  have he : leafH F w s (1/2) (F.H₁ w g d) =
      leafH F w s (1/2) (fun x => 2 * kNW F g k w d x - v x) := by
    refine congrArg (Norms.size (1/2)) (funext fun y => congrArg Complex.ofReal ?_)
    have hx := F.mem w (z := (s,y)) ⟨hs,trivial⟩
    rw [Phase.pullScalar,Phase.pullScalar,First.H₁_eq H d hx,FirstNormal.h_eq H d hx]
    unfold kNW
    ring
  rw [he]
  refine (leaf_sub ..).trans ((add_le_add ((leaf_scale ..).trans
    (mul_le_mul_right (paired_half H hsmall d hs) _)) hv).trans ?_)
  rw [← ofReal_norm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  refine le_trans (b := (2 * pairedCost CL + 1) * B) (le_of_eq (by ring)) ?_
  exact mul_le_mul_left le_add_self _

theorem height_half (hs : s ∈ times 2) :
    leafH F w s (1/2) (h F g w d) ≤ A * B := by
  refine (h_half H hsmall d s hs).trans ?_
  have hε := ENNReal.ofReal_le_one.mpr H.ambient.unit
  refine le_trans (b := heightCost CL * B) ?_ (mul_le_mul_left (le_add_self.trans le_self_add) _)
  exact (mul_le_mul_right (mul_le_of_le_one_right zero_le hε) _).trans_eq
    (by unfold heightCost; ring)

end Weak

def weakCost (CL : ℝ) := ENNReal.ofReal CL * ENNReal.ofReal (LapseMultipliers.constant CL) *
  Weak.coefficientCost CL * ENNReal.ofReal CL

theorem weakCost_finite (CL : ℝ) : weakCost CL < ⊤ := by
  have hh := Weak.coefficientCost_finite CL
  unfold weakCost
  finiteness

end Curvature.Initial.ForcedStrip.Forcing
