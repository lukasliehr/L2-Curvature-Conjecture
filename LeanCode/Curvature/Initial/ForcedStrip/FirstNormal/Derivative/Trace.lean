import Curvature.Initial.ForcedStrip.FirstNormal.Derivative.Inputs

/-!
# Trace of the first angular second form

Lemma 49.22 (`st:initial-angular:W-bounds`). Apply (P4) to the
covariant two-tensor. The order-zero comparison gives the second
norm with area and (P3)(i) gives the fourth norm on the same leaf.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (components componentsH leafLp stripLp magnitude)
open VectorTrace (magnitude_continuous)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w) {s : ℝ}

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
local notation "T" => F.T₁ w g d

include H

theorem firstTheta_trace (hs : s ∈ times 2) :
    componentsH F w s (1/2) (components T) ≤
      ENNReal.ofReal CL * F.firstThetaSize w g d :=
  (le_iSup₂_of_le s hs le_rfl).trans
    (H.calculus.traces.trace w τ.covariant T (H.inverse.regular_T₁ H.ambient d)
      (H.closure_finite d).2.1)

theorem firstTheta_leaf_four (hs : s ∈ times 2) :
    leafLp F g w s 4 (magnitude g T) ≤ ENNReal.ofReal CL ^ 2 * F.firstThetaSize w g d := by
  have ht := H.inverse.regular_T₁ H.ambient d
  have hu : Leaf.SmoothRow F w s (Leaf.ofReal (components T)) := by
    intro i
    exact Leaf.smooth_of_regular ((ht.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).post
      Complex.ofRealCLM.contDiff) s
  have he := H.calculus.leaf.norms.smooth F g w s hs τ.covariant hu
  have hf := firstTheta_trace H d hs
  have hh := he.fourth (hf.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (H.closure_finite d).2.1))
  rw [Leaf.lpRow_ofReal,Leaf.hRow_ofReal] at hh
  rw [sq,mul_assoc]
  exact hh.trans (mul_le_mul_right hf _)

include hsmall

theorem two_cost : Norms.upperCost 0 2 CL ε ≤ 72 := by
  have h₁ : Norms.cost 1 0 = 6 := by
    norm_num [Norms.cost,Norms.count,Fintype.card_congr LapseMultipliers.vectorIndex]
  have h₂ : Norms.cost 0 2 = 36 := by
    norm_num [Norms.cost,Norms.count,show Fintype.card (Slot 0 2) = 9 by decide]
  have hh := LapseMultipliers.vector_cost H hsmall
  rw [Norms.upperCost,h₁,ENNReal.ofReal_ofNat] at hh
  rw [Norms.upperCost,h₂,ENNReal.ofReal_ofNat,show (36:ℝ≥0∞) = 6*6 by norm_num,mul_assoc]
  exact (mul_le_mul_right hh 6).trans_eq (by norm_num)

theorem firstTheta_leaf_two (hs : s ∈ times 2) :
    leafLp F g w s 2 (magnitude g T) ≤ 72 * ENNReal.ofReal CL * F.firstThetaSize w g d := by
  have ht := H.inverse.regular_T₁ H.ambient d
  have hc (i : Slot 0 2) : Continuous (F.pullScalar w (components T i) s) :=
    (Leaf.smooth_of_regular (ht.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff) s).pull_continuous hs
  have hl : componentsH F w s 0 (components T) ≤ componentsH F w s (1/2) (components T) :=
    Finset.sum_le_sum fun _ _ => Norms.lower_le (by norm_num) _
  rw [mul_assoc]
  exact (Norms.tensor_comparison H.ambient hs (H.low.slope_bound w s hs) hc).1.trans
    (mul_le_mul' (two_cost H hsmall) (hl.trans (firstTheta_trace H d hs)))

theorem firstTheta_strip_four :
    stripLp F g w 4 (magnitude g T) ≤ 8 * (ENNReal.ofReal CL ^ 2 * F.firstThetaSize w g d) := by
  simpa using bulk_of_uniform H hsmall (by decide : 0 < (4:ℕ))
    (magnitude_continuous H (H.inverse.regular_T₁ H.ambient d))
    (A := ENNReal.ofReal CL ^ 2 * F.firstThetaSize w g d)
    (fun s hs => by simpa using firstTheta_leaf_four H d hs)

end Curvature.Initial.ForcedStrip.FirstNormal
