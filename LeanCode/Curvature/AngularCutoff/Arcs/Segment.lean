import Curvature.Initial.RoundCaps

/-!
# Normalized chords and great-circle segments

For `st:fm115-1:spherical-arcs`. The squared length of the point with
parameter `s` on the chord is `1 - s(1-s)d²`. A reverse triangle inequality
bounds its height over either endpoint from below. The arccosine of that
height is the parameter on the unit-speed arc.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Real RealInnerProductSpace Topology ContDiff
noncomputable section

namespace Curvature.AngularCutoff.Arcs
open Angular (Sphere Space σ planeAt roundAngle)

/-- The point with parameter `s` on the chord from `ν` to `w`. -/
def segment (ν w : Sphere) (s : ℝ) : Space := (1 - s) • ν.val + s • w.val

variable {ν w : Sphere} {s : ℝ}

theorem segment_eq (ν w : Sphere) (s : ℝ) : segment ν w s = ν.val + s • (w.val - ν.val) := by
  rw [segment]
  module

@[simp] theorem segment_zero (ν w : Sphere) : segment ν w 0 = ν.val := by simp [segment]

@[simp] theorem segment_one (ν w : Sphere) : segment ν w 1 = w.val := by simp [segment]

theorem segment_swap (ν w : Sphere) (s : ℝ) : segment ν w s = segment w ν (1 - s) := by
  simp only [segment, sub_sub_cancel, add_comm]

theorem inner_chord (ν w : Sphere) : ⟪ν.val, w.val⟫ = 1 - ‖w.val - ν.val‖ ^ 2 / 2 := by
  rw [norm_sub_rev, norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  ring

theorem segment_sq (ν w : Sphere) (s : ℝ) :
    ‖segment ν w s‖ ^ 2 = 1 - s * (1 - s) * ‖w.val - ν.val‖ ^ 2 := by
  rw [segment, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, inner_chord, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- The segment stays outside the ball of squared radius `1 - d²/4`. -/
theorem segment_lower (ν w : Sphere) (s : ℝ) :
    1 - ‖w.val - ν.val‖ ^ 2 / 4 ≤ ‖segment ν w s‖ ^ 2 := by
  rw [segment_sq]
  nlinarith [mul_nonneg (sq_nonneg (s - 1 / 2)) (sq_nonneg ‖w.val - ν.val‖)]

theorem segment_pos (h : ‖w.val - ν.val‖ < 2) (s : ℝ) : 0 < ‖segment ν w s‖ := by
  have hs := segment_lower ν w s
  have hd : 0 < (2 - ‖w.val - ν.val‖) * (2 + ‖w.val - ν.val‖) :=
    mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg two_pos (norm_nonneg _))
  refine lt_of_le_of_ne (norm_nonneg _) fun h₀ => ?_
  rw [← h₀] at hs
  nlinarith

theorem inner_segment (ν w : Sphere) (s : ℝ) :
    ⟪ν.val, segment ν w s⟫ = (1 - s) + s * ⟪ν.val, w.val⟫ := by
  rw [segment, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  ring

theorem inner_lower (hs : s ∈ Icc (0 : ℝ) 1) :
    ⟪ν.val, w.val⟫ * ‖segment ν w s‖ ≤ ⟪ν.val, segment ν w s⟫ := by
  have hc := Angular.abs_inner_unit_le ν w
  have hn : |‖segment ν w s‖ - s| ≤ 1 - s := by
    have h := abs_norm_sub_norm_le (segment ν w s) (s • w.val)
    rw [segment, add_sub_cancel_right, norm_smul, norm_smul, norm_eq_of_mem_sphere,
      norm_eq_of_mem_sphere, mul_one, mul_one, Real.norm_of_nonneg hs.1,
      Real.norm_of_nonneg (sub_nonneg.mpr hs.2)] at h
    exact h
  have hm : ⟪ν.val, w.val⟫ * (‖segment ν w s‖ - s) ≤ 1 - s := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hc hn (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [inner_segment]
  linarith

/-- The normalized point of the chord. -/
def normalized (ν w : Sphere) (s : ℝ) : Space := ‖segment ν w s‖⁻¹ • segment ν w s

theorem normalized_norm (h : ‖w.val - ν.val‖ < 2) (s : ℝ) : ‖normalized ν w s‖ = 1 := by
  rw [normalized, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (segment_pos h s).ne']

theorem normalized_height (h : ‖w.val - ν.val‖ < 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    ⟪ν.val, w.val⟫ ≤ ⟪ν.val, normalized ν w s⟫ := by
  rw [normalized, real_inner_smul_right, inv_mul_eq_div, le_div_iff₀ (segment_pos h s)]
  exact inner_lower hs

/-- The normalized chord is no farther from the first endpoint than the second is. -/
theorem normalized_first (h : ‖w.val - ν.val‖ < 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖normalized ν w s - ν.val‖ ≤ ‖w.val - ν.val‖ := by
  have hh := normalized_height h hs
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, norm_sub_sq_real, normalized_norm h, norm_eq_of_mem_sphere,
    norm_eq_of_mem_sphere, real_inner_comm ν.val w.val, real_inner_comm ν.val (normalized ν w s)]
  linarith

theorem normalized_second (h : ‖w.val - ν.val‖ < 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖normalized ν w s - w.val‖ ≤ ‖w.val - ν.val‖ := by
  have hh := normalized_first (ν := w) (w := ν) (s := 1 - s) (by rwa [norm_sub_rev])
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rwa [normalized, ← segment_swap, norm_sub_rev ν.val] at hh

/-- The normalized chord runs on the arc of length `roundAngle ν w`,
in either representation of its initial direction. -/
theorem normalized_arc (h : ‖w.val - ν.val‖ < 2) (hs : s ∈ Icc (0 : ℝ) 1) {e : Space}
    (he : ‖e‖ = 1) (ho : ⟪ν.val, e⟫ = 0)
    (hw : Real.cos (roundAngle ν w) • ν.val + Real.sin (roundAngle ν w) • e = w.val) :
    ∃ r ∈ Icc 0 (roundAngle ν w), Real.cos r • ν.val + Real.sin r • e = normalized ν w s := by
  have hθ := Angular.roundAngle_mem ν w
  set θ := roundAngle ν w
  set c := ‖segment ν w s‖⁻¹
  have hc : 0 < c := inv_pos.mpr (segment_pos h s)
  have hq : segment ν w s = ((1 - s) + s * Real.cos θ) • ν.val + (s * Real.sin θ) • e := by
    rw [segment, ← hw]
    module
  have hz : normalized ν w s =
      (c * ((1 - s) + s * Real.cos θ)) • ν.val + (c * (s * Real.sin θ)) • e := by
    rw [mul_smul, mul_smul, ← smul_add, ← hq]
    rfl
  have hν : ⟪ν.val, ν.val⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have ha : ⟪ν.val, normalized ν w s⟫ = c * ((1 - s) + s * Real.cos θ) := by
    rw [hz, inner_add_right, real_inner_smul_right, real_inner_smul_right, ho, hν]
    ring
  have hb : 0 ≤ c * (s * Real.sin θ) :=
    mul_nonneg hc.le (mul_nonneg hs.1 (Real.sin_nonneg_of_mem_Icc hθ))
  have hu : (c * ((1 - s) + s * Real.cos θ)) ^ 2 + (c * (s * Real.sin θ)) ^ 2 = 1 := by
    have hn := normalized_norm h s
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hz, norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_right, ho, norm_smul, norm_smul, norm_eq_of_mem_sphere, he, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hn
    linarith
  have hl := normalized_height h hs
  rw [ha, ← Angular.cos_roundAngle] at hl
  refine ⟨Real.arccos (c * ((1 - s) + s * Real.cos θ)), ⟨Real.arccos_nonneg _, ?_⟩, ?_⟩
  · exact (Real.arccos_le_arccos hl).trans_eq (Real.arccos_cos hθ.1 hθ.2)
  · rw [Real.cos_arccos (by nlinarith) (by nlinarith), Real.sin_arccos, hz,
      show 1 - (c * ((1 - s) + s * Real.cos θ)) ^ 2 = (c * (s * Real.sin θ)) ^ 2 by linarith,
      Real.sqrt_sq hb]

end Curvature.AngularCutoff.Arcs
