import Curvature.Initial.ForcedStrip.First.Parabolic

/-!
# Closing the first angular bounds at a uniform threshold

Theorem 49.24 (`st:initial-angular:first-theorem`). Combine the
lapse, second form, ordinary traces and joint graph estimate before
absorbing. Finiteness of the sum follows from (Q), independently of
the estimate. The constant Cartesian vector e has Euclidean norm one.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.First
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Norms (timeSup leafH mixedH stripSup)
open FirstThresholds (joint)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def scale (CL C : ℝ) :=
  lapseCost CL C + (FirstTheta.constant CL + FirstNormal.constant CL) * (lapseCost CL C + 1)

def thresholdOf (CL C : ℝ) := min (joint CL) (6 * scale CL C)⁻¹

def combined (F : Phase) (g : Field) (w : Sphere) (d : Direction w) :=
  F.A₁ w g d + F.firstThetaSize w g d + ordinary F g w d + FirstNormal.jointSize F g w d

theorem scale_one {CL C : ℝ} (hc : 1 ≤ CL) (hC : 0 ≤ C) : 1 ≤ scale CL C := by
  have ht := FirstTheta.constant_pos hc
  have hn := FirstNormal.constant_pos hc
  have hl := lapseCost_one hc hC
  exact hl.trans (le_add_of_nonneg_right (by positivity))

theorem thresholdOf_mem {CL C : ℝ} (hc : 1 ≤ CL) (hC : 0 ≤ C) :
    thresholdOf CL C ∈ Ioc (0:ℝ) (min (joint CL) (VectorTrace.threshold CL)) := by
  have hj := (FirstThresholds.positive hc).2.2.2.2.2
  have h := zero_lt_one.trans_le (scale_one hc hC)
  have he : thresholdOf CL C ≤ joint CL := min_le_left ..
  exact ⟨lt_min hj (by positivity),le_min he (he.trans (min_le_right ..))⟩

private theorem scale_eq {CL C : ℝ} (hc : 1 ≤ CL) (hC : 0 ≤ C) :
    ENNReal.ofReal (scale CL C) =
      ENNReal.ofReal (lapseCost CL C) +
        (ENNReal.ofReal (FirstTheta.constant CL) + ENNReal.ofReal (FirstNormal.constant CL)) *
          (ENNReal.ofReal (lapseCost CL C) + 1) := by
  have ht := FirstTheta.constant_pos hc
  have hn := FirstNormal.constant_pos hc
  have hl := lapseCost_one hc hC
  unfold scale
  simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_add,ENNReal.ofReal_one]

private theorem absorb {B : ℝ≥0∞} {ε L : ℝ} (hb : B < ⊤)
    (hl : 0 < L) (hs : ε ≤ (6 * L)⁻¹)
    (he : B ≤ 2 + 3 * ENNReal.ofReal L * ENNReal.ofReal ε * B) : B ≤ 4 := by
  have hh : B ≤ 2 + ENNReal.ofReal (1/2) * B := by
    refine he.trans (add_le_add le_rfl (mul_le_mul_left ?_ _))
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [← one_div,le_div_iff₀ (by positivity)] at hs
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have ht := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_add (by norm_num) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofNat] at ht
  rw [← ENNReal.toReal_le_toReal hb.ne (by norm_num),ENNReal.toReal_ofNat]
  linarith

variable {τ : Types} {CL ε C : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hC : 0 ≤ C) (d : Direction w)

local notation "v" => F.v w g d
local notation "W" => F.W w g d
local notation "J" => FirstNormal.jointSize F g w d
local notation "B" => total F g w d
local notation "A" => F.A₁ w g d
local notation "T" => F.firstThetaSize w g d
local notation "M" => F.M₁ w g d
local notation "δ" => ENNReal.ofReal ε
local notation "R" => ENNReal.ofReal (scale CL C)
local notation "L" => ENNReal.ofReal (lapseCost CL C)

include H

theorem normal_sup : M ≤ 2 * (1 + J) := by
  have hr : stripSup F w (fun x => ‖W x - d.e‖) ≤ J := le_add_self.trans le_self_add
  refine iSup₂_le fun x hx => ?_
  have he : ‖d.e‖ₑ = 1 := by rw [← ofReal_norm,d.unit,ENNReal.ofReal_one]
  have hw : ‖W x‖ₑ ≤ 1 + J := by
    have hh := enorm_add_le d.e (W x - d.e)
    rw [add_sub_cancel,he] at hh
    have hy : ‖‖W x - d.e‖‖ₑ ≤ J := (le_iSup₂_of_le x hx le_rfl).trans hr
    rw [enorm_norm] at hy
    exact hh.trans (add_le_add_right hy _)
  refine le_trans ?_ (mul_le_mul_right hw _)
  rw [Real.enorm_of_nonneg (show 0 ≤ Continuity.length _ _ from Real.sqrt_nonneg _),
    ← ofReal_norm]
  have hl := ENNReal.ofReal_le_ofReal (VectorTrace.Elliptic.length_le_norm H.ambient x (W x))
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at hl
  exact hl

include hC

theorem combined_bound (hε : ε ≤ joint CL)
    (hsource : source F g w d ≤ ENNReal.ofReal C * δ * B) :
    combined F g w d ≤ R * δ * B := by
  have hv := lapse_bound H d hsource
  have hx : mixedH F w 2 2 v ≤ L * δ * B := (FirstNormal.A₁_two F g d).trans
    (le_self_add.trans hv)
  have ht := FirstTheta.estimate H hε d
  have hn := FirstNormal.joint_bound H hε d
  have ht' := ht.trans (add_le_add_left (mul_le_mul_right hx _) _)
  have hn' := hn.trans (mul_le_mul_right (add_le_add_left hx _) _)
  rw [scale_eq H.ambient.constant hC]
  unfold combined
  rw [add_right_comm A T]
  exact (add_le_add (add_le_add hv ht') hn').trans_eq (by unfold total; ring)

theorem total_le_four (hε : ε ≤ thresholdOf CL C)
    (hsource : source F g w d ≤ ENNReal.ofReal C * δ * B) : B ≤ 4 := by
  obtain ⟨hj,hs⟩ := le_min_iff.mp hε
  have hh := combined_bound H hC d hj hsource
  have ha : A + T ≤ R * δ * B := le_self_add.trans (le_self_add.trans hh)
  have hw : J ≤ R * δ * B := le_add_self.trans hh
  have hm := (normal_sup H d).trans (mul_le_mul_right (add_le_add_right hw 1) 2)
  apply absorb (total_finite H d) (zero_lt_one.trans_le (scale_one H.ambient.constant hC)) hs
  rw [show B = M + (A+T) from add_assoc ..]
  exact (add_le_add hm ha).trans_eq (by unfold total; ring)

end Curvature.Initial.ForcedStrip.First
