import Curvature.Coulomb.Restart.SkewFlux

/-!
# Constants for normalized Coulomb gauges

Definition `st:x3-043:gauge-constants`. With `C_R` of the normalized inverse, `C_∞` of the
supremum lemma and `C_B'` of the remainder,
`r₁ = min{1, (8C_RC_B')⁻¹, (60C_∞)⁻¹}`, `η₁ = min{1, r₁/(2C_R), (8C_RC_B')⁻¹}`,
`C₁ = 1 + 4C_R + C_B'(2C_R + 4C_R²)` and `γ₀ = min{η₁, r₁/(4C_R)}` are positive functions of
`(C_S,K)`.
-/

open Set
noncomputable section

namespace Curvature.Coulomb

/-- `r₁ = min{1, (8C_RC_B')⁻¹, (60C_∞)⁻¹}`. -/
def gaugeRadius (C K : ℝ) : ℝ :=
  min 1 (min (8 * inverseConstant C K * remainderConstant C)⁻¹ (60 * supConstant C)⁻¹)

/-- `η₁ = min{1, r₁/(2C_R), (8C_RC_B')⁻¹}`. -/
def gaugeThreshold (C K : ℝ) : ℝ :=
  min 1 (min (gaugeRadius C K / (2 * inverseConstant C K))
    (8 * inverseConstant C K * remainderConstant C)⁻¹)

/-- `C₁ = 1 + 4C_R + C_B'(2C_R + 4C_R²)`. -/
def gaugeConstant (C K : ℝ) : ℝ :=
  1 + 4 * inverseConstant C K +
    remainderConstant C * (2 * inverseConstant C K + 4 * inverseConstant C K ^ 2)

/-- `γ₀ = min{η₁, r₁/(4C_R)}`. -/
def windowThreshold (C K : ℝ) : ℝ :=
  min (gaugeThreshold C K) (gaugeRadius C K / (4 * inverseConstant C K))

variable {C K : ℝ}

theorem inverseConstant_one_le (hC : 1 ≤ C) : 1 ≤ inverseConstant C K := by
  have h₀ : 0 ≤ C := zero_le_one.trans hC
  have h : 0 ≤ √6 + 3 * √3 / 4 * C ^ 3 * K ^ 2 := by positivity
  rw [inverseConstant, add_assoc]
  exact le_add_of_nonneg_right h

theorem remainderConstant_one_le (hC : 1 ≤ C) : 1 ≤ remainderConstant C := by
  have h₀ : 0 ≤ C := zero_le_one.trans hC
  have h : 0 ≤ remainderRate C := by
    unfold remainderRate
    positivity
  exact le_add_of_nonneg_right (mul_nonneg h (Real.exp_pos _).le)

theorem supConstant_pos (hC : 1 ≤ C) : 0 < supConstant C :=
  mul_pos four_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hC) _)

theorem gaugeRadius_pos (hC : 1 ≤ C) : 0 < gaugeRadius C K := by
  have h₁ := zero_lt_one.trans_le (inverseConstant_one_le (K := K) hC)
  have h₂ := zero_lt_one.trans_le (remainderConstant_one_le hC)
  have h₃ := supConstant_pos hC
  exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))

theorem gaugeThreshold_pos (hC : 1 ≤ C) : 0 < gaugeThreshold C K := by
  have h₁ := zero_lt_one.trans_le (inverseConstant_one_le (K := K) hC)
  have h₂ := zero_lt_one.trans_le (remainderConstant_one_le hC)
  have h₃ := gaugeRadius_pos (K := K) hC
  exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))

theorem gaugeConstant_one_le (hC : 1 ≤ C) : 1 ≤ gaugeConstant C K := by
  have h₁ := zero_lt_one.trans_le (inverseConstant_one_le (K := K) hC)
  have h₂ := zero_lt_one.trans_le (remainderConstant_one_le hC)
  have h : 0 ≤ 4 * inverseConstant C K +
      remainderConstant C * (2 * inverseConstant C K + 4 * inverseConstant C K ^ 2) := by
    positivity
  rw [gaugeConstant, add_assoc]
  exact le_add_of_nonneg_right h

theorem windowThreshold_pos (hC : 1 ≤ C) : 0 < windowThreshold C K := by
  have h₁ := zero_lt_one.trans_le (inverseConstant_one_le (K := K) hC)
  have h₃ := gaugeRadius_pos (K := K) hC
  exact lt_min (gaugeThreshold_pos hC) (by positivity)

/-- Definition `st:x3-043:gauge-constants`: the denominators and the four constants are positive
functions of `(C_S,K)`. -/
theorem gaugeConstants_pos (hC : 1 ≤ C) (_ : 1 ≤ K) :
    (0 < inverseConstant C K ∧ 0 < remainderConstant C ∧ 0 < supConstant C) ∧
      0 < gaugeRadius C K ∧ 0 < gaugeThreshold C K ∧ 0 < gaugeConstant C K ∧
        0 < windowThreshold C K :=
  ⟨⟨zero_lt_one.trans_le (inverseConstant_one_le hC),
    zero_lt_one.trans_le (remainderConstant_one_le hC), supConstant_pos hC⟩,
    gaugeRadius_pos hC, gaugeThreshold_pos hC, zero_lt_one.trans_le (gaugeConstant_one_le hC),
    windowThreshold_pos hC⟩

theorem gaugeRadius_le_one : gaugeRadius C K ≤ 1 := min_le_left _ _

theorem gaugeThreshold_le_one : gaugeThreshold C K ≤ 1 := min_le_left _ _

theorem windowThreshold_le : windowThreshold C K ≤ gaugeThreshold C K := min_le_left _ _

/-- `C_∞r₁ ≤ 1/60`. -/
theorem sup_radius (hC : 1 ≤ C) : supConstant C * gaugeRadius C K ≤ 1 / 60 := by
  have h := supConstant_pos hC
  have h₁ : gaugeRadius C K ≤ (60 * supConstant C)⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine (mul_le_mul_of_nonneg_left h₁ h.le).trans (le_of_eq ?_)
  field_simp

/-- `C_RC_B'r₁ ≤ 1/8`. -/
theorem radius_eighth (hC : 1 ≤ C) :
    inverseConstant C K * remainderConstant C * gaugeRadius C K ≤ 1 / 8 := by
  have h₁ := zero_lt_one.trans_le (inverseConstant_one_le (K := K) hC)
  have h₂ := zero_lt_one.trans_le (remainderConstant_one_le hC)
  have h : gaugeRadius C K ≤ (8 * inverseConstant C K * remainderConstant C)⁻¹ :=
    (min_le_right _ _).trans (min_le_left _ _)
  refine (mul_le_mul_of_nonneg_left h (mul_pos h₁ h₂).le).trans (le_of_eq ?_)
  field_simp

/-- `C_RC_B'η₁ ≤ 1/8`. -/
theorem threshold_eighth (hC : 1 ≤ C) :
    inverseConstant C K * remainderConstant C * gaugeThreshold C K ≤ 1 / 8 := by
  have h₁ := zero_lt_one.trans_le (inverseConstant_one_le (K := K) hC)
  have h₂ := zero_lt_one.trans_le (remainderConstant_one_le hC)
  have h : gaugeThreshold C K ≤ (8 * inverseConstant C K * remainderConstant C)⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine (mul_le_mul_of_nonneg_left h (mul_pos h₁ h₂).le).trans (le_of_eq ?_)
  field_simp

/-- `2C_Rη₁ ≤ r₁`. -/
theorem threshold_radius (hC : 1 ≤ C) :
    2 * inverseConstant C K * gaugeThreshold C K ≤ gaugeRadius C K := by
  have h₁ := zero_lt_one.trans_le (inverseConstant_one_le (K := K) hC)
  have h : gaugeThreshold C K ≤ gaugeRadius C K / (2 * inverseConstant C K) :=
    (min_le_right _ _).trans (min_le_left _ _)
  refine (mul_le_mul_of_nonneg_left h (mul_pos two_pos h₁).le).trans (le_of_eq ?_)
  field_simp

/-- `4C_Rγ₀ ≤ r₁`. -/
theorem window_radius (hC : 1 ≤ C) :
    4 * inverseConstant C K * windowThreshold C K ≤ gaugeRadius C K := by
  have h₁ := zero_lt_one.trans_le (inverseConstant_one_le (K := K) hC)
  have h : windowThreshold C K ≤ gaugeRadius C K / (4 * inverseConstant C K) := min_le_right _ _
  refine (mul_le_mul_of_nonneg_left h (mul_pos four_pos h₁).le).trans (le_of_eq ?_)
  field_simp

end Curvature.Coulomb
