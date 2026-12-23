import Curvature.Aggregation.ScalarSmoothing.Slice

/-!
# The multipliers of the averages

For Lemma `opt:physical`. Let `m = φ̂` with the kernel `e^{-2πi z·ξ}`. Since `φ` is even of integral
one, `1-m(ξ) = ∫ φ(z)(1-cos(2π z·ξ)) dz`, which gives `|1-m(ξ)| ≤ (2π|ξ|)²/2`. Moreover `|m| ≤ 1`,
and `(2π|ξ|)²|m(ξ)|` is bounded since `φ` is smooth with compact support. For `z_j = 2^{-j}z` the
sum of `z_j²|m_j|² + z_j⁻²|1-m_j|²` is bounded: every term is at most a constant times
`F(z_j)-F(z_{j+1})` with `F(z) = z²/(1+z²)`.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ContDiff Topology ENNReal RealInnerProductSpace Real SchwartzMap
noncomputable section

namespace Curvature.Aggregation.ScalarSmoothing

open Angular (Space)

/-- The length `ℓ_j = 2^{-j}`. -/
def len (j : ℕ) : ℝ := (2 ^ j)⁻¹

theorem len_pos (j : ℕ) : 0 < len j := by unfold len; positivity

theorem len_le_one (j : ℕ) : len j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem len_succ (j : ℕ) : len (j + 1) = len j / 2 := by
  rw [len,len,pow_succ,mul_inv,div_eq_mul_inv]

namespace Kernel

variable (K : Kernel)

theorem phase_integrable (ξ : Space) :
    Integrable fun z => K.φ z • (Real.fourierChar (-⟪z,ξ⟫) : ℂ) := by
  have hφ := K.smooth.continuous
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) K.compact.smul_right

theorem multiplier_le (ξ : Space) : ‖K.multiplier ξ‖ ≤ 1 := by
  rw [multiplier_eq,← K.mass]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
    (Eventually.of_forall fun z => ?_))
  change ‖K.φ z • (Real.fourierChar (-⟪z,ξ⟫) : ℂ)‖ = K.φ z
  rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg (K.nonneg z)]

/-- `m(ξ) = ∫ φ(z) cos(2π z·ξ) dz`, since `φ` is even. -/
theorem multiplier_cos (ξ : Space) :
    K.multiplier ξ = ((∫ z, K.φ z * Real.cos (2 * π * ⟪z,ξ⟫) : ℝ) : ℂ) := by
  have h₁ := K.multiplier_eq ξ
  have h₂ : K.multiplier ξ = ∫ z, K.φ z • (Real.fourierChar ⟪z,ξ⟫ : ℂ) := by
    rw [h₁,← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [K.even,inner_neg_left,neg_neg]
  have hi := K.phase_integrable ξ
  have hi' : Integrable fun z => K.φ z • (Real.fourierChar ⟪z,ξ⟫ : ℂ) := by
    have h := hi.comp_neg
    simpa only [K.even,inner_neg_left,neg_neg] using h
  have h₃ : K.multiplier ξ + K.multiplier ξ =
      ∫ z, (((2 : ℝ) * (K.φ z * Real.cos (2 * π * ⟪z,ξ⟫)) : ℝ) : ℂ) := by
    nth_rw 1 [h₁]
    rw [h₂,← integral_add hi hi']
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Real.fourierChar_apply,Complex.real_smul]
    rw [← mul_add]
    push_cast
    rw [Complex.cos,mul_neg,neg_mul]
    ring
  rw [integral_complex_ofReal,integral_const_mul] at h₃
  rw [← two_mul] at h₃
  push_cast at h₃
  exact mul_left_cancel₀ two_ne_zero h₃

/-- `|1-m(ξ)| ≤ (2π|ξ|)²/2`. -/
theorem one_sub_multiplier (ξ : Space) : ‖1 - K.multiplier ξ‖ ≤ (2 * π * ‖ξ‖) ^ 2 / 2 := by
  have hφ := K.smooth.continuous
  have hc : Integrable fun z => K.φ z * Real.cos (2 * π * ⟪z,ξ⟫) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) K.compact.mul_right
  have h₁ : 1 - K.multiplier ξ =
      ((∫ z, K.φ z * (1 - Real.cos (2 * π * ⟪z,ξ⟫)) : ℝ) : ℂ) := by
    have h : ∫ z, K.φ z * (1 - Real.cos (2 * π * ⟪z,ξ⟫)) =
        1 - ∫ z, K.φ z * Real.cos (2 * π * ⟪z,ξ⟫) := by
      simp only [mul_sub,mul_one]
      rw [integral_sub K.integrable hc,K.mass]
    rw [h,K.multiplier_cos ξ]
    push_cast
    rfl
  rw [h₁,Complex.norm_real]
  refine (norm_integral_le_of_norm_le (g := fun z => K.φ z * ((2 * π * ‖ξ‖) ^ 2 / 2))
    (K.integrable.mul_const _) (Eventually.of_forall fun z => ?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_of_nonneg (K.nonneg z)]
    by_cases hz : ‖z‖ ≤ 1
    · refine mul_le_mul_of_nonneg_left ?_ (K.nonneg z)
      rw [Real.norm_of_nonneg (by linarith [Real.cos_le_one (2 * π * ⟪z,ξ⟫)])]
      have h₂ := Real.one_sub_sq_div_two_le_cos (x := 2 * π * ⟪z,ξ⟫)
      have h₃ : |⟪z,ξ⟫| ≤ ‖ξ‖ := (abs_real_inner_le_norm z ξ).trans
        (mul_le_of_le_one_left (norm_nonneg ξ) hz)
      have h₄ : (2 * π * ⟪z,ξ⟫) ^ 2 ≤ (2 * π * ‖ξ‖) ^ 2 := by
        refine sq_le_sq' ?_ ?_ <;> nlinarith [abs_le.mp h₃,Real.pi_pos]
      linarith
    · rw [K.support z (not_le.mp hz),zero_mul,zero_mul]
  · rw [integral_mul_const,K.mass,one_mul]

/-- `(2π|ξ|)²|m(ξ)|` is bounded. -/
theorem multiplier_decay : ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ, (2 * π * ‖ξ‖) ^ 2 * ‖K.multiplier ξ‖ ≤ D := by
  have hs : HasCompactSupport fun z => (K.φ z : ℂ) := K.compact.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ fun z => (K.φ z : ℂ) := Complex.ofRealCLM.contDiff.comp K.smooth
  let Φ : 𝓢(Space, ℂ) := hs.toSchwartzMap hd
  obtain ⟨C,hC,h⟩ := (𝓕 Φ : 𝓢(Space, ℂ)).decay 2 0
  refine ⟨(2 * π) ^ 2 * C,by positivity,fun ξ => ?_⟩
  have h₁ := h ξ
  rw [norm_iteratedFDeriv_zero,SchwartzMap.fourier_coe] at h₁
  have h₂ : K.multiplier ξ = 𝓕 (Φ : Space → ℂ) ξ := rfl
  rw [h₂,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

end Kernel

/-! ### The sum over the scales -/

/-- One scale: with `F(z) = z²/(1+z²)` the two weights are at most a constant times `F(z)-F(z/2)`.
-/
theorem scale_step {z p q D : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hD : z ^ 2 * p ≤ D)
    (hq : 0 ≤ q) (hq₂ : q ≤ 2) (hq' : q ≤ z ^ 2 / 2) :
    z ^ 2 * p ^ 2 + (z⁻¹) ^ 2 * q ^ 2 ≤ ((1 + D) * (4 + D) + 10) / 3 *
      (z ^ 2 / (1 + z ^ 2) - (z / 2) ^ 2 / (1 + (z / 2) ^ 2)) := by
  rcases hz.eq_or_lt with rfl | hz
  · have : q = 0 := le_antisymm (by simpa using hq') hq
    simp [this]
  have h₁ : z ^ 2 / (1 + z ^ 2) - (z / 2) ^ 2 / (1 + (z / 2) ^ 2) =
      3 * z ^ 2 / ((1 + z ^ 2) * (4 + z ^ 2)) := by
    field_simp
    ring
  have h₂ : p ^ 2 * ((1 + z ^ 2) * (4 + z ^ 2)) ≤ (1 + D) * (4 + D) := by
    have h : p ^ 2 * ((1 + z ^ 2) * (4 + z ^ 2)) = (p + z ^ 2 * p) * (4 * p + z ^ 2 * p) := by ring
    rw [h]
    have : 0 ≤ z ^ 2 * p := by positivity
    gcongr <;> linarith
  have h₃ : q ^ 2 * ((1 + z ^ 2) * (4 + z ^ 2)) ≤ 10 * z ^ 4 := by
    have ha : q ^ 2 ≤ z ^ 4 / 4 := by nlinarith
    have hb : q ^ 2 ≤ z ^ 2 := by nlinarith
    have hc : q ^ 2 ≤ 4 := by nlinarith
    have hz₂ : 0 ≤ z ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hz₂,mul_le_mul_of_nonneg_left hc (sq_nonneg (z ^ 2))]
  have hw : 0 < (1 + z ^ 2) * (4 + z ^ 2) := by positivity
  rw [h₁,mul_div_assoc',le_div_iff₀ hw]
  have h₄ : (z⁻¹) ^ 2 * q ^ 2 * ((1 + z ^ 2) * (4 + z ^ 2)) ≤ 10 * z ^ 2 := by
    have h : (z⁻¹) ^ 2 * q ^ 2 * ((1 + z ^ 2) * (4 + z ^ 2)) =
        (z⁻¹) ^ 2 * (q ^ 2 * ((1 + z ^ 2) * (4 + z ^ 2))) := by ring
    rw [h]
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq ?_
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg z)]

namespace Kernel

variable (K : Kernel)

/-- The two weights of a scale: `z_j²|m_j|²` and `z_j⁻²|1-m_j|²` with `z_j = 2πℓ_j|ξ|`. -/
theorem scale_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ξ : Space),
    ∑ j ∈ Finset.range n, ((2 * π * ‖len j • ξ‖) ^ 2 * ‖K.multiplier (len j • ξ)‖ ^ 2 +
      ((2 * π * ‖len j • ξ‖)⁻¹) ^ 2 * ‖1 - K.multiplier (len j • ξ)‖ ^ 2) ≤ C := by
  obtain ⟨D,hD,h⟩ := K.multiplier_decay
  refine ⟨((1 + D) * (4 + D) + 10) / 3,by positivity,fun n ξ => ?_⟩
  let F : ℕ → ℝ := fun j => (2 * π * ‖len j • ξ‖) ^ 2 / (1 + (2 * π * ‖len j • ξ‖) ^ 2)
  have hF (j : ℕ) : 0 ≤ F j ∧ F j ≤ 1 :=
    ⟨by positivity,div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hs (j : ℕ) : 2 * π * ‖len (j + 1) • ξ‖ = 2 * π * ‖len j • ξ‖ / 2 := by
    rw [len_succ,norm_smul,norm_smul,Real.norm_of_nonneg (len_pos j).le,
      Real.norm_of_nonneg (by linarith [len_pos j])]
    ring
  calc _ ≤ ∑ j ∈ Finset.range n, ((1 + D) * (4 + D) + 10) / 3 * (F j - F (j + 1)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h₂ : ‖1 - K.multiplier (len j • ξ)‖ ≤ 2 := (norm_sub_le _ _).trans (by
          rw [norm_one]; linarith [K.multiplier_le (len j • ξ)])
        have h₁ := scale_step (z := 2 * π * ‖len j • ξ‖) (by positivity) (norm_nonneg _)
          (K.multiplier_le _) (h _) (norm_nonneg _) h₂ (K.one_sub_multiplier _)
        simp only [F,hs]
        exact h₁
    _ = ((1 + D) * (4 + D) + 10) / 3 * (F 0 - F n) := by
        rw [← Finset.mul_sum,Finset.sum_range_sub']
    _ ≤ ((1 + D) * (4 + D) + 10) / 3 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [(hF 0).2,(hF n).1]
    _ = _ := mul_one _

end Kernel

end Curvature.Aggregation.ScalarSmoothing
