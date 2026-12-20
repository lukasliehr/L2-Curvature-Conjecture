import Curvature.Extension.Classical.Low.Selection
import Curvature.Extension.Classical.Low.Seed
import Curvature.Extension.Classical.Agreement.Sign

/-!
# Uniform smallness and parity of the joined fields

The low-space bound of `st:classical-extension:low-properties` uses the
first derivative of the joined pair on the same input ball as the residual.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open Curvature.Hilbert.ImplicitBall (pair pair_norm)
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Extension.Classical.Low

open Residual
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

variable {c : Choices} {K : ℝ} {M : ℕ → ℝ} {s : Param → Correction} {d : Data}

def firstConstant (K : ℝ) (M : ℕ → ℝ) := 4 / 3 * K * M 1

def jointConstant (K : ℝ) (M : ℕ → ℝ) := firstConstant K M + M 1 * (firstConstant K M + 1)

def lowConstant (K CP : ℝ) (M : ℕ → ℝ) := max 1 (jointConstant K M * CP)

theorem ball_mem (h : Estimates c K M) (b : Branch c K M s) {p : P}
    (hp : p ∈ closedBall 0 (threshold τ K M)) :
    pair (selected s p) p ∈ ball (0 : Input) τ := by
  have hw : pair (0 : X) p ∈ admissible K M := h.sizes.shifted hp
  exact h.sizes.in_domain (Sizes.seed_small hw) (on_closed_ball h b hp).1

theorem joint_bound (h : Estimates c K M) (b : Branch c K M s) {p : P}
    (hp : p ∈ closedBall 0 (threshold τ K M)) :
    ‖selected s p‖ + ‖J (pair (selected s p) p)‖ ≤ jointConstant K M * ‖p‖ := by
  have hw : pair (0 : X) p ∈ admissible K M := h.sizes.shifted hp
  have hz : ‖selected s p‖ ≤ firstConstant K M * ‖p‖ := (b.estimate _ hw).1
  have hj := h.joined.linear_size (ball_mem h b hp)
  erw [pair_norm (selected s p) p] at hj
  refine (add_le_add hz (hj.trans (mul_le_mul_of_nonneg_left (add_le_add_left hz _)
    (h.sizes.M_pos 1 le_rfl).le))).trans_eq ?_
  unfold jointConstant
  ring

theorem low_bound (h : Estimates c K M) (b : Branch c K M s) {CP : ℝ}
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M))
    (hc : ‖d.seedClass c‖ ≤ CP * d.δ.toReal) :
    let a := d.seedClass c
    let z := selected s a
    ‖z‖ + ‖J (pair z a)‖ ≤ lowConstant K CP M * d.δ.toReal := by
  have hk := h.sizes.K_pos
  have hm := h.sizes.M_pos 1 le_rfl
  have hj : 0 ≤ jointConstant K M := by unfold jointConstant firstConstant; positivity
  exact (joint_bound h b hp).trans ((mul_le_mul_of_nonneg_left hc hj).trans
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      ENNReal.toReal_nonneg)))

theorem metric_decay {C : ℝ} {z : Correction}
    (hb : ‖z‖ + ‖J (pair z (d.seedClass c))‖ ≤ C * d.δ.toReal) (x : X) :
    p x ^ (1 / 2 : ℝ) * ‖d.joinedMetric c z x - eSym‖ ≤ supConstant * C * d.δ.toReal := by
  let y : Input := pair z (d.seedClass c)
  have he : d.joinedMetric c z x = eSym + (h y).representative x := metricField_eq y x
  rw [he, add_sub_cancel_left, mul_assoc]
  have hi : ‖h y‖ ≤ ‖J y‖ := WithLp.norm_fst_le _ (J y)
  exact (A_bound (h y) x).trans (mul_le_mul_of_nonneg_left
    (hi.trans ((le_add_of_nonneg_left (norm_nonneg z)).trans hb)) supConstant_pos.le)

theorem reversed_solution (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) :
    selected s (d.reversed.seedClass c) = signCorrection (selected s (d.seedClass c)) := by
  have hw : pair (0 : X) (d.seedClass c) ∈ admissible K M := h.sizes.shifted hp
  rw [Data.seedClass_reversed]
  exact (sign_rule h b hw).2.1

theorem joined_reversed (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) :
    d.reversed.joinedMetric c (selected s (d.reversed.seedClass c)) =
      d.joinedMetric c (selected s (d.seedClass c)) ∧
    d.reversed.joinedSecond c (selected s (d.reversed.seedClass c)) =ᵐ[volume]
      -d.joinedSecond c (selected s (d.seedClass c)) := by
  rw [reversed_solution h b hp]
  exact ⟨d.joinedMetric_reversed c _, d.joinedSecond_reversed c _⟩

end Curvature.Extension.Classical.Low
