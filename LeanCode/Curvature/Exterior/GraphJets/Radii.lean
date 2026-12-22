import Curvature.Exterior.Interior.Basic
import Curvature.Exterior.Polar
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Nested graph balls and bounded data in the interior norms

For `st:fd094-1:graph-jets`, one strictly smaller ball is used at each
order. A common volume bound suffices at both elliptic exponents.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal
noncomputable section

namespace Curvature.Exterior.GraphJets

open Interior (Space O μ)

def radius (j : ℕ) := 1/4 + ((2:ℝ)⁻¹)^j / 8

theorem quarter_lt_radius (j : ℕ) : 1/4 < radius j :=
  lt_add_of_pos_right _ (by positivity)

theorem radius_pos (j : ℕ) : 0 < radius j :=
  lt_trans (by norm_num) (quarter_lt_radius j)

@[simp] theorem radius_zero : radius 0 = 3/8 := by norm_num [radius]

theorem radius_strictAnti : StrictAnti radius := by
  intro j k hj
  have h := pow_right_strictAnti₀ (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num) hj
  unfold radius
  linarith only [h]

theorem radius_succ_lt (j : ℕ) : radius (j+1) < radius j :=
  radius_strictAnti (Nat.lt_succ_self j)

theorem radius_le (j : ℕ) : radius j ≤ 3/8 :=
  (radius_strictAnti.antitone (Nat.zero_le j)).trans_eq radius_zero

theorem radius_le_one (j : ℕ) : radius j ≤ 1 :=
  (radius_le j).trans (by norm_num)

theorem nested {j k : ℕ} (h : j ≤ k) : O (radius k) ⊆ O (radius j) :=
  ball_subset_ball (radius_strictAnti.antitone h)

theorem quarter_subset (j : ℕ) : O (1/4) ⊆ O (radius j) :=
  ball_subset_ball (quarter_lt_radius j).le

theorem outer_subset (j : ℕ) : O (radius j) ⊆ O (3/8) :=
  ball_subset_ball (radius_le j)

private theorem volume_bound {s : ℝ} (hs : s ≤ 1) : volume.real (O s) ≤ 8 := by
  have h : volume.real (O s) ≤ volume.real (O 1) :=
    measureReal_mono (ball_subset_ball hs) measure_ball_lt_top.ne
  refine h.trans ?_
  rw [O,(ball_volume (Or.inr rfl) (0 : Space) (by norm_num : (0:ℝ) < 1)).2.2]
  norm_num
  linarith only [Real.pi_lt_four]

/-- Continuity on the open ball suffices. The common constant is
independent of the radius, exponent and target space. -/
theorem bounded {E : Type*} [NormedAddCommGroup E] {u : Space → E} {s p L : ℝ}
    (hs : s ∈ Ioc (0:ℝ) 1) (hp : p = 6 ∨ p = 12)
    (hc : ContinuousOn u (O s)) (hb : ∀ x ∈ O s, ‖u x‖ ≤ L) :
    MemLp u (ENNReal.ofReal p) (μ s) ∧ (eLpNorm u (ENNReal.ofReal p) (μ s)).toReal ≤ 8*L := by
  have hp' : 1 ≤ p := by rcases hp with rfl|rfl <;> norm_num
  have hL : 0 ≤ L := (norm_nonneg _).trans (hb 0 (mem_ball_self hs.1))
  have h : ∀ᵐ x ∂μ s, ‖u x‖ ≤ L := (ae_restrict_mem measurableSet_ball).mono hb
  have he := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) h
  rw [μ,Measure.restrict_apply_univ,ENNReal.toReal_ofReal (zero_le_one.trans hp')] at he
  have hf : volume (O s) ^ p⁻¹ * ENNReal.ofReal L < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
      ENNReal.ofReal_lt_top
  refine ⟨⟨hc.aestronglyMeasurable measurableSet_ball,he.trans_lt hf⟩,
    (ENNReal.toReal_mono hf.ne he).trans ?_⟩
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hL]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow measureReal_nonneg (volume_bound hs.2) (by positivity)).trans
      (Real.rpow_le_self_of_one_le (by norm_num) (inv_le_one_of_one_le₀ hp'))) hL

end Curvature.Exterior.GraphJets
