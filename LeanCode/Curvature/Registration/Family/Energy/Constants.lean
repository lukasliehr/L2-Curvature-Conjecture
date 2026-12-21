import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.Linarith

/-!
# Uniform choices for strip energy

For Lemma 130.7 (`st:fm195-2:strip-energy`). The phase bound two turns
the coefficient in the restricted contraction estimate into four pi.
The choices here precede the family, the window and the scalar array.
-/

open Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Registration.Family.Energy

def coefficient (C' M : ℝ) := max 1 (max C' M)

def cutConstant (C' M : ℝ) := coefficient C' M * (1 + 4*π)

def threshold (C' M : ℝ) := min 1 (min (4*M)⁻¹ (56*cutConstant C' M)⁻¹)

def factor (Λ : ℝ) := 4 * √Λ + 6

def bound (C' M η : ℝ) (E F : ℝ≥0∞) :=
  ENNReal.ofReal (coefficient C' M) * (ENNReal.ofReal (4*π*η) * F + ENNReal.ofReal (η^2) * E)

variable {C' M Λ η : ℝ}

theorem one_le_coefficient (C' M : ℝ) : 1 ≤ coefficient C' M := le_max_left _ _

theorem le_coefficient (C' M : ℝ) :
    C' ≤ coefficient C' M ∧ M ≤ coefficient C' M :=
  ⟨(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩

theorem coefficient_pos (C' M : ℝ) : 0 < coefficient C' M :=
  zero_lt_one.trans_le (one_le_coefficient _ _)

theorem coefficient_le_cut (C' M : ℝ) :
    coefficient C' M ≤ cutConstant C' M ∧ coefficient C' M * (4*π) ≤ cutConstant C' M := by
  have hc := coefficient_pos C' M
  unfold cutConstant
  rw [mul_add,mul_one]
  constructor <;> first | apply le_add_of_nonneg_right | apply le_add_of_nonneg_left
  all_goals positivity

theorem cut_pos (C' M : ℝ) : 0 < cutConstant C' M :=
  (coefficient_pos _ _).trans_le (coefficient_le_cut _ _).1

theorem choices (hM : 1 ≤ M) (C' Λ : ℝ) :
    threshold C' M ∈ Ioc (0:ℝ) 1 ∧ 1 ≤ factor Λ := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hb := cut_pos C' M
  refine ⟨⟨?_,min_le_left _ _⟩,?_⟩
  · unfold threshold
    positivity
  · unfold factor
    linarith [Real.sqrt_nonneg Λ]

theorem small (hM : 1 ≤ M) (hη : η ∈ Ioc (0:ℝ) (threshold C' M)) :
    η ≤ 1 ∧ M*η ≤ 1/4 ∧ 14*cutConstant C' M*η ≤ 1/4 := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hη.2
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  have hb := cut_pos C' M
  have hm : 0 < M := zero_lt_one.trans_le hM
  rw [← one_div,le_div_iff₀ (by positivity)] at h₃ h₄
  exact ⟨h₁,by linarith only [h₃],by linarith only [h₄]⟩

theorem value_factor (hΛ : 1 ≤ Λ) : √(2*Λ) ≤ factor Λ ∧ 2 ≤ factor Λ := by
  have h : 0 ≤ Λ := by linarith
  have hs : √(2*Λ) ≤ 2*√Λ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt h,Real.sq_sqrt (by positivity)]
    linarith
  unfold factor
  constructor <;> linarith [Real.sqrt_nonneg Λ]

end Curvature.Registration.Family.Energy
