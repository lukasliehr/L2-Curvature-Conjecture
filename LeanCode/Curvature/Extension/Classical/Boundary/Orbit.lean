import Curvature.Extension.Classical.Boundary.Seed
import Curvature.Extension.Classical.Low.Estimate
import Curvature.Extension.Classical.Translation.Bounds
import Curvature.Extension.Classical.Translation

/-!
# Translation of the selected fields across the unit sphere

Proposition 42.9 (`st:classical-extension:smooth`, lines 792–817).
The translated fixed point stays in the uniqueness ball. The resulting
path identities concern the actual Hilbert classes and impose no support
condition on the correction.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open Curvature.Hilbert.ImplicitBall (pair pair_norm)
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Residual Low
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000

variable {c : Choices} {K : ℝ} {M : ℕ → ℝ} {s : Param → Correction} {d : Data}
    {a : X} {p : P}

def correctionPath (c : Choices) (d : Data) (s : Param → Correction) (a : X) :=
  s (pair a (seedPath c d a))

def joinedPath (c : Choices) (d : Data) (s : Param → Correction) (a : X) :=
  joined J s (pair a (seedPath c d a))

theorem correctionPath_zero (c : Choices) (d : Data) (s : Param → Correction) :
    correctionPath c d s 0 = selected s (d.seedClass c) := by
  rw [correctionPath, seedPath_zero, selected]

theorem joinedPath_zero (c : Choices) (d : Data) (s : Param → Correction) :
    joinedPath c d s 0 = J (pair (selected s (d.seedClass c)) (d.seedClass c)) := by
  rw [joinedPath, seedPath_zero]
  rfl

theorem seedPath_eq_zero (c : Choices) (hd : d.δ = 0) : seedPath c d = 0 := by
  obtain ⟨C, _, hc⟩ := seed_bound c
  have he := hc d
  rw [← d.norm_seedClass c, hd, mul_zero] at he
  have hz : d.seedClass c = 0 :=
    norm_le_zero_iff.mp (ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp he))
  funext a
  exact norm_le_zero_iff.mp ((norm_translateP a (d.seedClass c)).trans (by rw [hz]; erw [norm_zero, mul_zero]))

theorem Q_covariant (χ : Radial.Transition) (a : X) (u : Y) :
    translateCorrection a (Radial.Q χ 0 u) = Radial.Q χ a (Radial.translateY a u) := by
  obtain ⟨h₁, h₂⟩ := Radial.Q_translate χ a u
  apply Subtype.ext
  apply (WithLp.equiv 2 (A Sym × T Sym)).injective
  exact Prod.ext (Space.ext (on_top ((translateSpace_repr a _).trans h₁)))
    (Space.ext (on_top ((translateSpace_repr a _).trans h₂)))

theorem threshold_le_one (h : Estimates c K M) : threshold τ K M ≤ 1 := by
  linarith [h.sizes.threshold_le, h.sizes.radius_lt, τ_bounds.1]

private theorem window_arithmetic {u v t : ℝ} (ht : t ≤ 1) (ht' : 0 < t)
    (hu : 0 ≤ u) (ha : u < t/4) (hv : v ≤ (1+u)*t) : u+v < 2*t := by
  nlinarith [mul_le_of_le_one_right hu ht]

theorem translate_window (h : Estimates c K M) (hp : p ∈ closedBall 0 (threshold τ K M))
    (ha : ‖a‖ < threshold τ K M / 4) :
    pair a (translateP a p) ∈ admissible K M := by
  have ht := threshold_le_one h
  rw [mem_closedBall, dist_zero_right] at hp
  have hn := (norm_translateP a p).trans (mul_le_mul_of_nonneg_left hp (by positivity))
  change pair a (translateP a p) ∈ ball (0 : Param) (2 * threshold τ K M)
  rw [mem_ball, dist_zero_right]
  erw [pair_norm]
  exact window_arithmetic ht h.sizes.threshold_pos (norm_nonneg _) ha hn

theorem translate_radius (h : Estimates c K M) (b : Branch c K M s)
    (hp : p ∈ closedBall 0 (threshold τ K M)) (ha : ‖a‖ < threshold τ K M / 4) :
    translateCorrection a (selected s p) ∈ closedBall 0 (Selection.radius τ K M) := by
  have hw : pair (0 : X) p ∈ admissible K M := h.sizes.shifted hp
  have hz : ‖selected s p‖ ≤ Selection.radius τ K M / 3 :=
    (b.estimate _ hw).1.trans (b.estimate _ hw).2
  rw [mem_closedBall, dist_zero_right]
  refine (norm_translateCorrection _ _).trans ?_
  have h₁ : 1 + ‖a‖ ≤ 2 := by linarith [threshold_le_one h]
  exact (mul_le_mul h₁ hz (norm_nonneg _) (by norm_num)).trans
    (by linarith [h.sizes.radius_pos])

theorem translate_selected (h : Estimates c K M) (b : Branch c K M s)
    (hp : p ∈ closedBall 0 (threshold τ K M)) (ha : ‖a‖ < threshold τ K M / 4) :
    s (pair a (translateP a p)) = translateCorrection a (selected s p) := by
  have hw := translate_window h hp ha
  have hz := translate_radius h b hp ha
  have hy := ball_mem h b hp
  have hy' : translateInput a (pair (selected s p) p) ∈ ball (0 : Input) τ :=
    h.sizes.in_domain (Sizes.seed_small hw) hz
  symm
  apply b.unique _ hw _ hz
  change translateCorrection a (selected s p) = Radial.Q c.transition a
    (F (translateInput a (pair (selected s p) p)))
  rw [F_translate hy hy', ← Q_covariant]
  exact congrArg (translateCorrection a) (on_closed_ball h b hp).2.1

private theorem joined_argument (s : Param → Correction) (a : X) (p : P)
    (he : s (pair a (translateP a p)) = translateCorrection a (selected s p)) :
    pair (s (pair a (translateP a p))) (pair a (translateP a p)).snd =
      translateInput a (pair (selected s p) p) := by
  rw [he]
  rfl

theorem translate_joined (h : Estimates c K M) (b : Branch c K M s)
    (hp : p ∈ closedBall 0 (threshold τ K M)) (ha : ‖a‖ < threshold τ K M / 4) :
    joined J s (pair a (translateP a p)) =
      translateP a (J (pair (selected s p) p)) := by
  have he := translate_selected h b hp ha
  have hw := translate_window h hp ha
  have hz := translate_radius h b hp ha
  have hy := ball_mem h b hp
  have hy' : translateInput a (pair (selected s p) p) ∈ ball (0 : Input) τ :=
    h.sizes.in_domain (Sizes.seed_small hw) hz
  exact (congrArg J (joined_argument s a p he)).trans (J_translate hy hy')

theorem orbit (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M))
    (ha : ‖a‖ < threshold τ K M / 4) :
    correctionPath c d s a = translateCorrection a (selected s (d.seedClass c)) ∧
    joinedPath c d s a = translateP a (J (pair (selected s (d.seedClass c)) (d.seedClass c))) :=
  ⟨translate_selected h b hp ha, translate_joined h b hp ha⟩

theorem orbit_eventually (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) :
    (∀ᶠ a in 𝓝 0, correctionPath c d s a = translateCorrection a (selected s (d.seedClass c))) ∧
    ∀ᶠ a in 𝓝 0, joinedPath c d s a =
      translateP a (J (pair (selected s (d.seedClass c)) (d.seedClass c))) := by
  have ha : ∀ᶠ a : X in 𝓝 0, ‖a‖ < threshold τ K M / 4 := by
    exact continuous_norm.continuousAt.eventually (gt_mem_nhds
      (show ‖(0:X)‖ < threshold τ K M / 4 by rw [norm_zero]; exact div_pos h.sizes.threshold_pos (by norm_num)))
  exact ⟨ha.mono fun _ hx => (orbit h b hp hx).1, ha.mono fun _ hx => (orbit h b hp hx).2⟩

private theorem path_smooth_base {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → E}
    {u : Parameters X E → G} {r : ℝ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f)
    (hu : ContDiffOn ℝ (∞ : ℕ∞ω) u (ball 0 r)) (hp : pair (0 : X) (f 0) ∈ ball 0 r) :
    ContDiffAt ℝ (∞ : ℕ∞ω) (fun a => u (pair a (f a))) 0 :=
  (hu.contDiffAt (isOpen_ball.mem_nhds hp)).comp 0
    (WithLp.contDiff_toLp.contDiffAt.comp (0:X) (contDiffAt_id.prodMk hf.contDiffAt))

theorem orbit_smooth (h : Estimates c K M) (b : Branch c K M s)
    (hp : d.seedClass c ∈ closedBall 0 (threshold τ K M)) :
    ContDiffAt ℝ (∞ : ℕ∞ω) (correctionPath c d s) 0 ∧
    ContDiffAt ℝ (∞ : ℕ∞ω) (joinedPath c d s) 0 := by
  have hw : pair (0 : X) (seedPath c d 0) ∈ admissible K M := by
    rw [seedPath_zero]
    exact h.sizes.shifted hp
  exact ⟨path_smooth_base (seedPath_smooth c d) b.smooth hw,
    path_smooth_base (seedPath_smooth c d) (b.joined_regular h.sizes h.joined).1 hw⟩

end Curvature.Extension.Classical.Boundary
