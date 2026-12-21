import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The prescribed radial cutoff

Lemma `st:fm014-1:cutoffs`. Both dimension two and dimension three
are covered by the same construction. The radius at which the cutoff
vanishes is the arithmetic mean of the two supplied radii.
-/

open Set Metric
open scoped ContDiff
noncomputable section

namespace Curvature.LocalCutoffs

variable {V : Type*} [NormedAddCommGroup V] {a b : ℝ}

def cutoff (a b : ℝ) (x : V) :=
  expNegInvGlue (((a+b)/2)^2 - ‖x‖^2) /
    (expNegInvGlue (((a+b)/2)^2 - ‖x‖^2) + expNegInvGlue (‖x‖^2 - a^2))

theorem denominator_pos (ha : 0 < a) (hab : a < b) (x : V) :
    0 < expNegInvGlue (((a+b)/2)^2 - ‖x‖^2) + expNegInvGlue (‖x‖^2 - a^2) := by
  rcases le_or_gt (‖x‖^2) (a^2) with h|h
  · have hs : a^2 < ((a+b)/2)^2 := by nlinarith
    exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (sub_pos.mpr (h.trans_lt hs)))
      (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (sub_pos.mpr h))

theorem vanish (x : V) (hx : (a+b)/2 ≤ ‖x‖) (h : 0 ≤ (a+b)/2) :
    cutoff a b x = 0 := by
  rw [cutoff,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ h hx 2)),
    zero_div]

theorem radial [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ ∞ (cutoff (V := V) a b) ∧ (∀ x : V, cutoff a b x ∈ Icc (0:ℝ) 1) ∧
    EqOn (cutoff a b) 1 (closedBall (0 : V) a) ∧
    tsupport (cutoff (V := V) a b) ⊆ closedBall 0 (Real.sqrt (((a+b)/2)^2)) ∧
    closedBall (0 : V) (Real.sqrt (((a+b)/2)^2)) ⊆ ball 0 b ∧
    HasCompactSupport (cutoff (V := V) a b) := by
  have hp : 0 ≤ (a+b)/2 := by linarith
  rw [Real.sqrt_sq hp]
  have hs : tsupport (cutoff (V := V) a b) ⊆ closedBall 0 ((a+b)/2) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h => hx (vanish x h.le hp))
  have hd := denominator_pos (V := V) ha hab
  refine ⟨?_,fun x => ⟨div_nonneg (expNegInvGlue.nonneg _) (hd x).le,
    (div_le_one (hd x)).mpr (le_add_of_nonneg_right (expNegInvGlue.nonneg _))⟩,
    ?_,hs,closedBall_subset_ball (by linarith),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs⟩
  · have hn := contDiff_norm_sq ℝ (E := V) (n := ∞)
    have h₁ := expNegInvGlue.contDiff.comp
      ((contDiff_const (c := ((a+b)/2)^2)).sub hn)
    have h₂ := expNegInvGlue.contDiff.comp (hn.sub (contDiff_const (c := a^2)))
    exact h₁.div (h₁.add h₂) (fun x => (hd x).ne')
  · intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    have hz := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg x) hx 2))
    have h := hd x
    rw [hz,add_zero] at h
    rw [cutoff,hz,add_zero,div_self h.ne']
    rfl

end Curvature.LocalCutoffs
