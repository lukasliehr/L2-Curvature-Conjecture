import Curvature.Sobolev.Morrey.Average

/-!
# Pointwise Morrey estimates for smooth fields

For two distinct points at distance `r`, averaging over the first ball
and enlarging it inside the second ball gives the exact factor `2^d`.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Real Topology

namespace Curvature.Sobolev.Morrey

variable {d : ℕ} [NeZero d] {R p : ℝ} {E : Type*} [NormedAddCommGroup E]
    {u : Domain d → E}

def holderConstant (d : ℕ) (p : ℝ) :=
  constant d p * (1 + (2 : ℝ) ^ ((d : ℝ) + exponent d p))

theorem holderConstant_nonneg (hp : (d : ℝ) < p) : 0 ≤ holderConstant d p :=
  mul_nonneg (constant_nonneg hp) (by positivity)

omit [NeZero d] in
private theorem average_bound {a b : ℝ≥0∞} (x : Domain d) (hR : 0 < R)
    {F G : Domain d → ℝ≥0∞} (hF : Measurable F) (h : ∀ y, a ≤ F y + G y)
    (hb : (∫⁻ y in ball x R, F y) + (∫⁻ y in ball x R, G y) ≤ volume (ball x R) * b) :
    a ≤ b := by
  apply (ENNReal.mul_le_mul_iff_right (measure_ball_pos volume x hR).ne'
    measure_ball_lt_top.ne).mp
  rw [← lintegral_add_left hF] at hb
  apply le_trans _ hb
  rw [mul_comm, ← Measure.restrict_apply_univ, ← lintegral_const]
  exact lintegral_mono h

theorem pair_bound (hu : Continuous u) (x y : Domain d) (hxy : x ≠ y) {A B : ℝ≥0∞}
    (hx : deviation u x ‖x-y‖ ≤ volume (ball x ‖x-y‖) * A)
    (hy : deviation u y (2*‖x-y‖) ≤ volume (ball y (2*‖x-y‖)) * B) :
    ‖u x - u y‖ₑ ≤ A + ENNReal.ofReal ((2 : ℝ)^d) * B := by
  have hr := norm_sub_pos_iff.mpr hxy
  have hs : ball x ‖x-y‖ ⊆ ball y (2*‖x-y‖) := by
    intro z hz
    rw [mem_ball, two_mul]
    exact (dist_triangle z x y).trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hz)
      (dist_eq_norm x y).le)
  have he : volume (ball y (2*‖x-y‖)) =
      volume (ball x ‖x-y‖) * ENNReal.ofReal ((2 : ℝ)^d) := by
    have := unitVolume_pos d
    rw [ball_volume _ (by positivity), ball_volume _ hr, ← ENNReal.ofReal_mul (by positivity),
      mul_pow]
    congr 1
    ring
  have hm : Measurable (fun z ↦ ‖u z - u x‖ₑ) := (hu.sub continuous_const).enorm.measurable
  apply average_bound x hr (G := fun z ↦ ‖u z - u y‖ₑ) hm
  · intro z
    calc
      _ = ‖(u x - u z) + (u z - u y)‖ₑ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (enorm_add_le _ _).trans_eq (by rw [enorm_sub_rev])
  · rw [mul_add, ← mul_assoc, ← he]
    exact add_le_add hx ((lintegral_mono_set hs).trans hy)

variable [NormedSpace ℝ E]

theorem smooth_sup (hu : ContDiff ℝ 1 u) (hp : (d : ℝ) < p) (x : Domain d) :
    ‖u x‖ₑ ≤ ENNReal.ofReal (unitVolume d ^ (-1 / p : ℝ)) * eLpNorm u (ENNReal.ofReal p) volume +
      ENNReal.ofReal (constant d p) * eLpNorm (classicalGradient u) (ENNReal.ofReal p) volume := by
  apply average_bound x one_pos (G := fun y ↦ ‖u y - u x‖ₑ) hu.continuous.enorm.measurable
  · intro y
    calc
      _ = ‖u y + (u x - u y)‖ₑ := by rw [add_sub_cancel]
      _ ≤ _ := (enorm_add_le _ _).trans_eq (by rw [enorm_sub_rev])
  · have hh := deviation_morrey hu x one_pos hp
    rw [Real.one_rpow, mul_one] at hh
    rw [mul_add]
    exact add_le_add (field_average hu.continuous x (gt_one hp)) hh

theorem smooth_holder (hu : ContDiff ℝ 1 u) (hp : (d : ℝ) < p)
    (x y : Domain d) (hxy : x ≠ y) :
    ‖u x - u y‖ₑ ≤ ENNReal.ofReal (holderConstant d p * ‖x-y‖ ^ exponent d p) *
      eLpNorm (classicalGradient u) (ENNReal.ofReal p) volume := by
  have hr := norm_sub_pos_iff.mpr hxy
  have hc := constant_nonneg hp
  apply (pair_bound hu.continuous x y hxy (deviation_morrey hu x hr hp)
    (deviation_morrey hu y (by positivity) hp)).trans_eq
  rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), Real.mul_rpow (by norm_num) hr.le,
    holderConstant, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  congr 2
  ring

end Curvature.Sobolev.Morrey
