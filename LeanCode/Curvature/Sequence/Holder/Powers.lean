import Curvature.Analysis.Sequence
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Positive powers and scalar arithmetic

Lemma 8.4 (`st:xb-008:inverse-powers`) and (B15) of
`st:sequence:background`. All assertions about extended powers
include both zero and infinity.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Sequence

theorem inverse_powers {s : ℝ} (hs : 0 < s) :
    StrictMono (fun x : ℝ≥0∞ => x ^ s) ∧ StrictMono (fun x : ℝ≥0∞ => x ^ (1 / s)) ∧
    Function.LeftInverse (fun x : ℝ≥0∞ => x ^ (1 / s)) (fun x => x ^ s) ∧
    Function.RightInverse (fun x : ℝ≥0∞ => x ^ (1 / s)) (fun x => x ^ s) := by
  refine ⟨ENNReal.strictMono_rpow_of_pos hs, ENNReal.strictMono_rpow_of_pos (by positivity),
    fun x => ?_, fun x => ?_⟩
  · dsimp only
    rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]
  · dsimp only
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one]

namespace Background

theorem real_powers {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s t : ℝ) :
    (x*y)^s = x^s * y^s ∧ x^(s*t) = (x^s)^t ∧ √x = x^(1/2:ℝ) ∧
    x^(0:ℝ) = 1 ∧ (s ≠ 0 → (0:ℝ)^s = 0) ∧
    (0 < x → x^s = Real.exp (s * Real.log x) ∧ x^(s+t) = x^s * x^t) ∧
    (0 ≤ s → 0 ≤ t → x^(s+t) = x^s * x^t) ∧
    (0 ≤ s → Continuous (fun z : ℝ => z^s)) ∧
    (x ≤ y → 0 ≤ s → x^s ≤ y^s) ∧ (1 ≤ x → s ≤ t → x^s ≤ x^t) ∧
    (0 < x → x ≤ 1 → s ≤ t → x^t ≤ x^s) := by
  refine ⟨Real.mul_rpow hx hy,Real.rpow_mul hx _ _,Real.sqrt_eq_rpow _,Real.rpow_zero _,
    Real.zero_rpow,fun h => ⟨?_,Real.rpow_add h _ _⟩,Real.rpow_add_of_nonneg hx,
    Real.continuous_rpow_const,Real.rpow_le_rpow hx,Real.rpow_le_rpow_of_exponent_le,
    Real.rpow_le_rpow_of_exponent_ge⟩
  rw [Real.rpow_def_of_pos h,mul_comm]

theorem extended_powers (x y : ℝ≥0∞) (s t : ℝ) :
    (0 ≤ s → (x*y)^s = x^s * y^s) ∧ x^(s*t) = (x^s)^t ∧
    (x ≤ y → 0 ≤ s → x^s ≤ y^s) ∧
    (0 < s → StrictMono (fun z : ℝ≥0∞ => z^s) ∧ StrictMono (fun z : ℝ≥0∞ => z^(1/s)) ∧
      (x^s)^(1/s) = x ∧ (x^(1/s))^s = x) := by
  refine ⟨ENNReal.mul_rpow_of_nonneg x y,ENNReal.rpow_mul _ _ _,ENNReal.rpow_le_rpow,fun hs => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := inverse_powers hs
  exact ⟨h₁,h₂,h₃ x,h₄ x⟩

theorem ofReal_arithmetic {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ENNReal.ofReal (u+v) = ENNReal.ofReal u + ENNReal.ofReal v ∧
    ENNReal.ofReal (u*v) = ENNReal.ofReal u * ENNReal.ofReal v ∧
    ENNReal.ofReal (u^v) = ENNReal.ofReal u ^ v :=
  ⟨ENNReal.ofReal_add hu hv, ENNReal.ofReal_mul hu, (ENNReal.ofReal_rpow_of_nonneg hu hv).symm⟩

theorem log_exp :
    StrictMonoOn Real.log (Ioi 0) ∧
    (∀ x y : ℝ, x ≠ 0 → y ≠ 0 → Real.log (x*y) = Real.log x + Real.log y) ∧
    (∀ x : ℝ, 0 < x → Real.exp (Real.log x) = x) ∧ StrictMono Real.exp ∧
    (∀ s t : ℝ, Real.exp (s+t) = Real.exp s * Real.exp t) :=
  ⟨Real.strictMonoOn_log,fun _ _ => Real.log_mul,fun _ => Real.exp_log,
    Real.exp_strictMono,Real.exp_add⟩

end Background
end Curvature.Sequence
