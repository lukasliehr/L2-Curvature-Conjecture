import Curvature.Einstein.Weights.Radial

/-!
# The cubic transition

In `st:fd029-6:cutoffs` the polynomial and both constant branches
have matching values and vanishing derivatives at the joins.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Weights

private theorem join_deriv {f g f' g' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (he : f a = g a) (hd : f' a = g' a) (s : ℝ) :
    HasDerivAt (fun x => if x ≤ a then f x else g x)
      (if s ≤ a then f' s else g' s) s := by
  rcases lt_trichotomy s a with hs | rfl | hs
  · rw [if_pos hs.le]
    apply (hf s).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs] with x hx using if_pos (le_of_lt hx)
  · let h := fun x => if x ≤ s then f x else g x
    have hl : HasDerivWithinAt h (f' s) (Iic s) s :=
      (hf s).hasDerivWithinAt.congr (fun _ hx => if_pos hx) (if_pos le_rfl)
    have hr : HasDerivWithinAt h (f' s) (Ici s) s := by
      rw [hd]
      refine (hg s).hasDerivWithinAt.congr ?_ ((if_pos le_rfl).trans he)
      intro x hx
      rcases (show s ≤ x from hx).eq_or_lt with rfl|hx
      · exact (if_pos le_rfl).trans he
      · exact if_neg hx.not_ge
    rw [if_pos le_rfl]
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using hl.union hr
  · rw [if_neg hs.not_ge]
    apply (hg s).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with x hx using if_neg (not_le_of_gt hx)

def theta (s : ℝ) : ℝ :=
  if s ≤ 1 then 0 else if s ≤ 2 then 3*(s-1)^2 - 2*(s-1)^3 else 1

theorem theta_zero (s : ℝ) (hs : s ≤ 1) : theta s = 0 := if_pos hs

theorem theta_one (s : ℝ) (hs : 2 ≤ s) : theta s = 1 := by
  rcases hs.eq_or_lt with rfl|h
  · norm_num [theta]
  · simp [theta,show ¬s ≤ 1 by linarith,h.not_ge]

theorem theta_middle {s : ℝ} (hs : s ∈ Ioo (1:ℝ) 2) :
    theta s = 3*(s-1)^2 - 2*(s-1)^3 := by
  rw [theta,if_neg hs.1.not_ge,if_pos hs.2.le]

theorem theta_hasDerivAt (s : ℝ) :
    HasDerivAt theta (if s ≤ 1 then 0 else if s ≤ 2 then 6*(s-1)*(2-s) else 0) s := by
  have hp (x : ℝ) : HasDerivAt (fun t => 3*(t-1)^2 - 2*(t-1)^3) (6*(x-1)*(2-x)) x := by
    have h := (hasDerivAt_id' x).sub_const (1:ℝ)
    convert ((h.pow 2).const_mul 3).sub ((h.pow 3).const_mul 2) using 1 <;> try rfl
    norm_num
    ring
  exact join_deriv (f' := fun _ => 0) (g' := fun t => if t ≤ 2 then 6*(t-1)*(2-t) else 0)
    (a := 1) (fun x => hasDerivAt_const x (0:ℝ))
    (join_deriv (a := 2) (f' := fun t => 6*(t-1)*(2-t)) (g' := fun _ => 0)
      hp (fun x => hasDerivAt_const x (1:ℝ)) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) s

theorem theta_smooth : ContDiff ℝ 1 theta := by
  refine contDiff_one_iff_deriv.mpr ⟨fun s => (theta_hasDerivAt s).differentiableAt,?_⟩
  rw [show deriv theta = fun s =>
    if s ≤ 1 then 0 else if s ≤ 2 then 6*(s-1)*(2-s) else 0 from
    funext fun s => (theta_hasDerivAt s).deriv]
  have hc : Continuous (fun t : ℝ => 6*(t-1)*(2-t)) := by fun_prop
  refine Continuous.if_le continuous_const
    (Continuous.if_le hc continuous_const continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro x hx
    norm_num [show x = 2 from hx]
  · intro x hx
    norm_num [show x = 1 from hx]

theorem theta_slope (s : ℝ) : deriv theta s ∈ Icc (0:ℝ) (3/2) := by
  rw [(theta_hasDerivAt s).deriv,mem_Icc]
  split
  · norm_num
  split
  · rename_i h₁ h₂
    exact ⟨mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith),
      by nlinarith [sq_nonneg (2*s-3)]⟩
  norm_num

theorem theta_mono : Monotone theta :=
  monotone_of_deriv_nonneg (theta_smooth.differentiable one_ne_zero) (fun s => (theta_slope s).1)

theorem theta_bounds (s : ℝ) : theta s ∈ Icc (0:ℝ) 1 := by
  constructor
  · rcases le_total s 1 with h|h
    · exact (theta_zero s h).ge
    · exact (theta_zero 1 le_rfl).ge.trans (theta_mono h)
  · rcases le_total 2 s with h|h
    · exact (theta_one s h).le
    · exact (theta_mono h).trans (theta_one 2 le_rfl).le

theorem theta_deriv (s : ℝ) : |deriv theta s| ≤ 2 := by
  rw [abs_of_nonneg (theta_slope s).1]
  exact (theta_slope s).2.trans (by norm_num)

end Curvature.Einstein.Weights
