import Curvature.Heat.Bands.Symbols
import Curvature.Atoms.WeakRegular.Quarter

/-!
# Quarter powers on the companion support

The low band is included. All powers below are real powers at
positive bases, including the negative exponent in the second
estimate of `sc:heat:exact-band-interface`.
-/

open Filter Set
open scoped Topology Real
noncomputable section

namespace Curvature.Heat.Bands
open ClosedForm (quarterSymbol)

def upper (j : ℕ) := (2:ℝ) ^ (5/4:ℝ) * (2:ℝ) ^ ((j:ℝ)/2)
def lower (j : ℕ) := 2 * (2:ℝ) ^ (-((j:ℝ)/2))

theorem upper_pos (j : ℕ) : 0 < upper j := by unfold upper; positivity
theorem lower_pos (j : ℕ) : 0 < lower j := by unfold lower; positivity

theorem dyadic_fourth (j : ℕ) : ((2:ℝ) ^ ((j:ℝ)/2)) ^ 4 = 4 ^ j := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (j:ℝ)/2 * ↑(4:ℕ) = (2:ℝ) * (j:ℝ) by push_cast; ring,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),Real.rpow_two]
  norm_num

theorem upper_fourth (j : ℕ) : upper j ^ 4 = 32 * 4 ^ j := by
  rw [upper,mul_pow,dyadic_fourth,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (5/4:ℝ) * ↑(4:ℕ) = ↑(5:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

theorem lower_fourth (j : ℕ) : lower j ^ 4 = 16 / 4 ^ j := by
  rw [lower,mul_pow,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_pow,dyadic_fourth,div_eq_mul_inv]
  norm_num

theorem window_bounds {j : ℕ} {a : ℝ} (h : a ∈ window j) :
    (4:ℝ)^j/16 ≤ 1+a ∧ 1+a ≤ 32*4^j := by
  have hh : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
  constructor
  · rcases eq_or_ne j 0 with rfl|hj
    · rw [window_zero] at h
      norm_num
      linarith [h.1]
    have he := h.1
    rw [if_neg hj] at he
    linarith
  · have he := h.2
    rw [pow_add] at he
    linarith

theorem quarter_val {a : ℝ} (ha : 0 ≤ a) :
    Symbol.val quarterSymbol a = ((1+a)⁻¹) ^ (1/4:ℝ) := by
  rw [Symbol.val,ClosedForm.quarterSymbol_apply,Symbol.point_eq ha]

private theorem quarter_pow {u : ℝ} (hu : 0 ≤ u) : (u ^ (1/4:ℝ)) ^ 4 = u := by
  rw [← Real.rpow_mul_natCast hu,show (1/4:ℝ) * ↑(4:ℕ) = 1 by norm_num,Real.rpow_one]

theorem upper_window {j : ℕ} {a : ℝ} (ha : 0 ≤ a) (h : a ∈ window j) :
    (1+a) ^ (1/4:ℝ) ≤ upper j := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (upper_pos j).le
  rw [upper_fourth,quarter_pow (by positivity)]
  exact (window_bounds h).2

theorem lower_window {j : ℕ} {a : ℝ} (ha : 0 ≤ a) (h : a ∈ window j) :
    ((1+a)⁻¹) ^ (1/4:ℝ) ≤ lower j := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (lower_pos j).le
  rw [lower_fourth,quarter_pow (by positivity),← inv_div]
  exact inv_anti₀ (by positivity) (window_bounds h).1

namespace Cutoff
variable (C : Cutoff) {a : ℝ}

/-- The quarter-order inverse, localized to one companion band. -/
def amplified (j : ℕ) : Symbol :=
  Symbol.cutoff (fun a => (1+a) ^ (1/4:ℝ) * C.companion j a)
    (((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/4)).comp
      (continuous_const.add continuous_id)).mul (C.companion_continuous j)).continuousOn
    ((C.companion_eventually j).mono fun _ h => by rw [h,mul_zero])

theorem amplified_val (j : ℕ) (ha : 0 ≤ a) :
    Symbol.val (C.amplified j) a = (1+a) ^ (1/4:ℝ) * C.companion j a :=
  Symbol.cutoff_val _ _ _ ha

theorem quarter_amplified (j : ℕ) : quarterSymbol * C.amplified j = C.wide j := by
  refine Symbol.ext fun a ha => ?_
  rw [Symbol.val_mul,quarter_val ha,C.amplified_val j ha,C.wide_val j ha,
    Real.inv_rpow (by positivity),inv_mul_cancel_left₀ (by positivity)]

theorem norm_amplified (j : ℕ) : ‖C.amplified j‖ ≤ upper j := by
  refine (Symbol.norm_le (upper_pos j).le).mpr fun a ha => ?_
  rw [C.amplified_val j ha]
  by_cases h : C.companion j a = 0
  · rw [h,mul_zero,abs_zero]
    exact (upper_pos j).le
  obtain ⟨hl,hu⟩ := C.companion_range j a
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) hu).trans (upper_window ha (C.companion_mem j ha h))

theorem norm_damped (j : ℕ) : ‖C.wide j * quarterSymbol‖ ≤ lower j := by
  refine (Symbol.norm_le (lower_pos j).le).mpr fun a ha => ?_
  rw [Symbol.val_mul,C.wide_val j ha,quarter_val ha]
  by_cases h : C.companion j a = 0
  · rw [h,zero_mul,abs_zero]
    exact (lower_pos j).le
  obtain ⟨hl,hu⟩ := C.companion_range j a
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (by positivity) hu).trans (lower_window ha (C.companion_mem j ha h))

end Cutoff
end Curvature.Heat.Bands
