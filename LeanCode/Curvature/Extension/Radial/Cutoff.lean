import Curvature.Extension.Radial.Notation

/-!
# The six outward cones

Part 5, `st:ce-radial-b:cutoff`. We take the six signed Cartesian unit vectors
and normalize one translated copy of the fixed radial cutoff at each vector.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Extension.Radial

abbrev Dir := Spatial × Bool

def axis (d : Dir) : X := EuclideanSpace.single d.1 (if d.2 then 1 else -1)

@[simp] theorem card_dir : Fintype.card Dir = 6 := by simp [Dir, Spatial]

@[simp] theorem norm_axis (d : Dir) : ‖axis d‖ = 1 := by
  rw [axis, PiLp.norm_single]
  split <;> simp

def cone (d : Dir) : Set X := {x | ∃ (t : ℝ) (z : X), 0 < t ∧ ‖z - axis d‖ ≤ 1 / 8 ∧ x = t • z}

def bump (d : Dir) (z : X) : ℝ := Sobolev.cutoff ((16 : ℝ) • (z - axis d))

def density (d : Dir) (z : X) : ℝ := bump d z / ∫ w, bump d w

theorem bump_smooth (d : Dir) : ContDiff ℝ ∞ (bump d) :=
  Sobolev.cutoff_smooth.comp (by fun_prop)

theorem bump_one (d : Dir) {z : X} (hz : ‖z - axis d‖ ≤ 1 / 16) : bump d z = 1 := by
  apply Sobolev.cutoff_one
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
  linarith

theorem bump_zero (d : Dir) {z : X} (hz : 1 / 8 ≤ ‖z - axis d‖) : bump d z = 0 := by
  apply Sobolev.cutoff_zero
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
  linarith

theorem bump_support (d : Dir) : tsupport (bump d) ⊆ closedBall (axis d) (1 / 8) := by
  refine closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_closedBall
  intro z hz
  exact bump_zero d (le_of_not_ge <| by simpa [mem_closedBall, dist_eq_norm] using hz)

theorem bump_compact (d : Dir) : HasCompactSupport (bump d) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (bump_support d)

theorem bump_integrable (d : Dir) : Integrable (bump d) :=
  (bump_smooth d).continuous.integrable_of_hasCompactSupport (bump_compact d)

theorem bump_mass_pos (d : Dir) : 0 < ∫ w, bump d w := by
  apply (bump_smooth d).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (bump_compact d) (fun _ => Sobolev.cutoff_nonneg _) (x := axis d)
  rw [bump_one d (by simp)]
  norm_num

theorem density_smooth (d : Dir) : ContDiff ℝ ∞ (density d) := (bump_smooth d).div_const _

theorem density_nonneg (d : Dir) (z : X) : 0 ≤ density d z :=
  div_nonneg (Sobolev.cutoff_nonneg _) (bump_mass_pos d).le

theorem density_integrable (d : Dir) : Integrable (density d) := (bump_integrable d).div_const _

theorem density_mass (d : Dir) : ∫ w, density d w = 1 := by
  unfold density
  rw [integral_div, div_self (bump_mass_pos d).ne']

theorem density_support (d : Dir) : tsupport (density d) ⊆ closedBall (axis d) (1 / 8) := by
  refine (closure_mono ?_).trans (bump_support d)
  exact Function.support_subset_iff'.mpr fun z hz => by
    rw [density, Function.notMem_support.mp hz, zero_div]

theorem norm_bounds {d : Dir} {z : X} (hz : ‖z - axis d‖ ≤ 1 / 8) :
    7 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 9 / 8 := by
  have H := abs_norm_sub_norm_le z (axis d)
  rw [norm_axis] at H
  exact ⟨by linarith [(abs_le.mp (H.trans hz)).1], by linarith [(abs_le.mp (H.trans hz)).2]⟩

/-- At least one of the signed coordinates is at least half the radius.
This suffices for the upper plateau of the transition. -/
theorem exists_outward_axis (x : X) : ∃ d : Dir, ‖x‖ / 2 ≤ ⟪axis d, x⟫ := by
  by_contra! h
  have H (i : Spatial) : x i ^ 2 < (‖x‖ / 2) ^ 2 := by
    have hu := h (i, true)
    have hl := h (i, false)
    simp [axis, EuclideanSpace.inner_single_left] at hu hl
    have h₀ : 0 < (‖x‖ / 2 - x i) * (‖x‖ / 2 + x i) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Spatial)) (fun i _ => H i)
  rw [← EuclideanSpace.real_norm_sq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  nlinarith [sq_nonneg ‖x‖]

def angularWeight (χ : Transition) (d : Dir) (x : X) : ℝ := χ (4 * ⟪axis d, x⟫ / ‖x‖ - 1)

def denominator (χ : Transition) (x : X) : ℝ := ∑ d, angularWeight χ d x

def angular (χ : Transition) (d : Dir) (x : X) : ℝ := angularWeight χ d x / denominator χ x

def theta (χ : Transition) (d : Dir) (x : X) : ℝ :=
  χ (2 * ‖x‖ - 1) * angular χ d x

theorem denominator_ge_one (χ : Transition) {x : X} (hx : x ≠ 0) : 1 ≤ denominator χ x := by
  obtain ⟨d, hd⟩ := exists_outward_axis x
  have he : angularWeight χ d x = 1 := by
    apply χ.one
    rw [le_sub_iff_add_le, le_div_iff₀ (norm_pos_iff.mpr hx)]
    linarith
  rw [← he]
  exact Finset.single_le_sum (f := fun a => angularWeight χ a x)
    (fun _ _ => χ.nonneg _) (Finset.mem_univ _)

theorem theta_zero_near (χ : Transition) (d : Dir) {x : X} (hx : ‖x‖ ≤ 1 / 2) :
    theta χ d x = 0 := by
  rw [theta, χ.zero (by linarith : 2 * ‖x‖ - 1 ≤ 1 / 10), zero_mul]

@[simp] theorem theta_zero (χ : Transition) (d : Dir) : theta χ d 0 = 0 :=
  theta_zero_near χ d (by simp)

theorem theta_range (χ : Transition) (d : Dir) (x : X) : theta χ d x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hD := denominator_ge_one χ hx
  have ha : 0 ≤ angular χ d x := div_nonneg (χ.nonneg _) (zero_le_one.trans hD)
  have hb : angular χ d x ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le hD)).mpr ((χ.le_one _).trans hD)
  exact ⟨mul_nonneg (χ.nonneg _) ha, mul_le_one₀ (χ.le_one _) ha hb⟩

theorem sum_theta (χ : Transition) (x : X) : ∑ d, theta χ d x = χ (2 * ‖x‖ - 1) := by
  by_cases hx : x = 0
  · rw [hx, χ.zero (by norm_num : 2 * ‖(0 : X)‖ - 1 ≤ 1 / 10)]
    simp
  unfold theta angular
  rw [← Finset.mul_sum, ← Finset.sum_div]
  exact congrArg (χ (2 * ‖x‖ - 1) * ·)
    (div_self (zero_lt_one.trans_le (denominator_ge_one χ hx)).ne') |>.trans (mul_one _)

theorem sum_theta_exterior (χ : Transition) {x : X} (hx : 1 ≤ ‖x‖) : ∑ d, theta χ d x = 1 :=
  (sum_theta χ x).trans (χ.one (by linarith))

theorem angularWeight_smooth (χ : Transition) (d : Dir) {x : X} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (angularWeight χ d) x := by
  have hn := (contDiffAt_id (n := ∞) (𝕜 := ℝ)).norm ℝ hx
  exact χ.smooth.contDiffAt.comp x
    (((contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id)).div hn
      (norm_ne_zero_iff.mpr hx)).sub contDiffAt_const)

theorem angular_smooth (χ : Transition) (d : Dir) {x : X} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (angular χ d) x :=
  (angularWeight_smooth χ d hx).div
    (ContDiffAt.sum fun a _ => angularWeight_smooth χ a hx)
    (zero_lt_one.trans_le (denominator_ge_one χ hx)).ne'

theorem theta_smooth (χ : Transition) (d : Dir) : ContDiff ℝ ∞ (theta χ d) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : X) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    exact theta_zero_near χ d (le_of_lt (by simpa [mem_ball] using hy))
  exact (χ.smooth.contDiffAt.comp x
    ((contDiffAt_const.mul (contDiffAt_id.norm ℝ hx)).sub contDiffAt_const)).mul
    (angular_smooth χ d hx)

theorem angular_scale (χ : Transition) (d : Dir) {t : ℝ} (ht : 0 < t) (x : X) :
    angular χ d (t • x) = angular χ d x := by
  have h (a : Dir) : angularWeight χ a (t • x) = angularWeight χ a x := by
    unfold angularWeight
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le,
      ← mul_assoc, mul_comm 4 t, mul_assoc, mul_div_mul_left _ _ ht.ne']
  simp only [angular, denominator, h]

theorem angular_active {χ : Transition} {d : Dir} {y : X} (hy : theta χ d y ≠ 0) :
    ‖y‖ / 4 < ⟪axis d, y⟫ := by
  have hy0 : y ≠ 0 := by rintro rfl; exact hy (theta_zero _ _)
  by_contra! h
  have hχ : χ (4 * ⟪axis d, y⟫ / ‖y‖ - 1) = 0 :=
    χ.zero (by rw [sub_le_iff_le_add, div_le_iff₀ (norm_pos_iff.mpr hy0)]
               nlinarith [norm_nonneg y])
  exact hy (by rw [theta, angular, angularWeight, hχ, zero_div, mul_zero])

theorem cone_increases_radius {χ : Transition} {d : Dir} {y z : X}
    (hy : theta χ d y ≠ 0) (hz : z ∈ cone d) : ‖y‖ < ‖y + z‖ := by
  obtain ⟨t, w, ht, hw, rfl⟩ := hz
  have ha := angular_active hy
  rw [real_inner_comm] at ha
  have hb := (abs_le.mp (abs_real_inner_le_norm y (w - axis d))).1
  rw [inner_sub_right] at hb
  have hinner : 0 < ⟪y, w⟫ := by nlinarith [norm_nonneg y]
  have h := norm_add_sq_real y (t • w)
  rw [real_inner_smul_right] at h
  nlinarith [mul_pos ht hinner, sq_nonneg ‖t • w‖, norm_nonneg y, norm_nonneg (y + t • w)]

end Curvature.Extension.Radial
