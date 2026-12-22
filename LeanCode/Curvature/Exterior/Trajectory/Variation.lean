import Curvature.Exterior.Trajectory.Growth

/-!
# Uniform operator bounds for the trajectory

For `st:fd094-1:trajectory`, isolate the one-block term of the
partition formula. The other terms use only lower positive orders
of the trajectory. The prescribed velocity supplies a factor b for
every term, independently of the order of the outer derivative.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Trajectory

open Harmonic (X)
open Optical.JetProducts (jet jet_le term)
open Momentum (remainder remainder_nonneg opNorm_le)

variable {s b t A K : ℝ} {Z W : Field} {j m : ℕ} {y : X}

def bound (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => max (bound A m)
      ((1+4*remainder (m+1) A (bound A m)) * Real.exp (4*A))

theorem one_le_bound (A : ℝ) (m : ℕ) : 1 ≤ bound A m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [bound]; exact ih.trans (le_max_left ..)

theorem identity_bound (hj : 0 < j) (y : X) :
    ‖iteratedFDeriv ℝ j (id : X → X) y‖ ≤ 1 := by
  cases j with
  | zero => omega
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (id : X → X) =
      fun _ => ContinuousLinearMap.id ℝ X from funext fun _ => fderiv_id]
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => (one_mul ‖v‖).symm.le
    rw [iteratedFDeriv_const_of_ne hk.ne',Pi.zero_apply,norm_zero]
    exact zero_le_one

namespace Flow

variable (h : Flow s W Z)
include h

theorem velocity_bound (ht : t ∈ Icc 0 s) (hy : y ∈ inner) (hj : 0 < j)
    (hW : jet j (slice W t) (slice Z t y) ≤ A*b)
    (hK : 1 ≤ K) (hZ : ∀ k, 0 < k → k < j → ‖iteratedFDeriv ℝ k (slice Z t) y‖ ≤ K)
    {u : Fin j → X} (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖variation (velocity W Z) y u t‖ ≤
      A*b*‖variation Z y u t‖ + remainder j A K * b := by
  have hf := (Momentum.smooth_parameter h.field ht).contDiffAt
    (isOpen_ball.mem_nhds (h.maps t ht hy))
  have hg := (h.path_smooth ht).contDiffAt (isOpen_ball.mem_nhds hy)
  have he : ‖fderiv ℝ (slice W t) (slice Z t y)‖ ≤ A*b := by
    rw [← norm_iteratedFDeriv_one]
    exact (term hj).trans hW
  refine (Momentum.split_bound hj le_rfl hf hg hK hW hZ hu).trans ?_
  exact add_le_add ((fderiv ℝ (slice W t) _).le_of_opNorm_le he _)
    (le_of_eq (by unfold remainder; ring))

theorem variation_growth (hA : 0 ≤ A) (hb : b ∈ Icc (0:ℝ) 2) (hK : 1 ≤ K)
    (hW : ∀ t ∈ Icc 0 s, ∀ z ∈ outer, jet (m+1) (slice W t) z ≤ A*b)
    (hy : y ∈ inner) (ht : t ∈ Icc 0 s)
    (hlower : ∀ r ∈ Icc 0 s, jet m (slice Z r) y ≤ K)
    {u : Fin (m+1) → X} (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖variation Z y u t‖ ≤ (1+4*remainder (m+1) A K) * Real.exp (4*A) := by
  have hB := remainder_nonneg (m+1) hA (zero_le_one.trans hK)
  have h₀ : ‖variation Z y u 0‖ ≤ 1 := by
    rw [variation,h.initial_jet hy]
    exact ((iteratedFDeriv ℝ (m+1) (id : X → X) y).unit_le_opNorm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hu)).trans (identity_bound (Nat.succ_pos m) _)
  refine growth (Z := variation Z y u) (V := variation (velocity W Z) y u)
    h.time hb hA hB (h.path_continuous hy u) (h.velocity_continuous hy u)
    h₀ (fun _ hr => h.velocity_derivative hr hy u) ?_ ht
  intro r hr
  exact h.velocity_bound hr hy (Nat.succ_pos m) (hW _ hr _ (h.maps r hr hy)) hK
    (fun _ _ hk => (term (Nat.le_of_lt_succ hk)).trans (hlower r hr)) hu

theorem path_jet (hA : 0 ≤ A) (hb : b ∈ Icc (0:ℝ) 2)
    (hW : ∀ t ∈ Icc 0 s, ∀ z ∈ outer, jet m (slice W t) z ≤ A*b)
    (hy : y ∈ inner) (ht : t ∈ Icc 0 s) :
    jet m (slice Z t) y ≤ bound A m := by
  induction m generalizing t with
  | zero =>
    refine jet_le fun j hj => ?_
    rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero,bound]
    exact (mem_ball_zero_iff.mp (h.maps _ ht hy)).le.trans (by norm_num)
  | succ m ih =>
    have hK := one_le_bound A m
    have hh (r) (hr : r ∈ Icc 0 s) : jet m (slice Z r) y ≤ bound A m :=
      ih (fun v hv z hz => (Optical.JetProducts.mono (Nat.le_succ m)).trans
        (hW v hv z hz)) hr
    refine jet_le fun j hj => ?_
    rw [bound]
    rcases Nat.eq_or_lt_of_le hj with rfl|hlt
    · have hB := remainder_nonneg (m+1) hA (zero_le_one.trans hK)
      refine le_trans ?_ (le_max_right ..)
      exact opNorm_le (by positivity) fun _ hu => h.variation_growth hA hb hK hW hy ht hh hu
    exact (term (Nat.le_of_lt_succ hlt)).trans ((hh t ht).trans (le_max_left ..))

end Flow
end Curvature.Exterior.Trajectory
