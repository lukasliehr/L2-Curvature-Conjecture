import Curvature.Optical.Section.Background.Integration

/-!
# Products and powers of lengths

Lemmas `st:xb-139:holder` and `st:xb-152:bounded-lp`. All norms are extended. A bounded
square integrable function lies in every larger exponent, with the bound of the
pointwise majorant.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The extended norms of a nonnegative function. -/
theorem length_norm {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    (∀ p : ℝ, 1 ≤ p → eLpNorm w (ENNReal.ofReal p) μ =
      (∫⁻ x, ENNReal.ofReal (w x) ^ p ∂μ) ^ (1 / p)) ∧
    eLpNorm w ⊤ μ = essSup (fun x => ENNReal.ofReal (w x)) μ := by
  have he (x : X) : ‖w x‖ₑ = ENNReal.ofReal (w x) := Real.enorm_of_nonneg (hw x)
  constructor
  · intro p hp
    have h0 := zero_lt_one.trans_le hp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr h0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal h0.le]
    simp only [he]
  · rw [eLpNorm_exponent_top,eLpNormEssSup]
    simp only [he]

/-- Hölder's inequality for products of lengths. -/
theorem holder {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v) {a b c : ℝ≥0∞}
    (he : a⁻¹ + b⁻¹ = c⁻¹) (h₁ : eLpNorm u a μ < ⊤) (h₂ : eLpNorm v b μ < ⊤) :
    eLpNorm (fun x => u x * v x) c μ ≤ eLpNorm u a μ * eLpNorm v b μ ∧
      eLpNorm u a μ * eLpNorm v b μ < ⊤ :=
  ⟨Optical.Section.Background.holder_mul (𝕜 := ℝ) hu.aestronglyMeasurable hv.aestronglyMeasurable he,
    ENNReal.mul_lt_top h₁ h₂⟩

variable {E : Type*} [NormedAddCommGroup E] {f : X → E}

/-- The bound of a power by a pointwise majorant. -/
theorem bounded_lp (hf : MemLp f 2 μ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) {r : ℝ}
    (hr : 2 ≤ r) : MemLp f (ENNReal.ofReal r) μ ∧
      eLpNorm f (ENNReal.ofReal r) μ ^ r ≤ ENNReal.ofReal (M ^ (r - 2)) * eLpNorm f 2 μ ^ 2 := by
  have h0 : 0 < r := by linarith
  have h₂ : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,ENNReal.toReal_ofNat,
      ← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have hb : eLpNorm f (ENNReal.ofReal r) μ ^ r ≤
      ENNReal.ofReal (M ^ (r - 2)) * eLpNorm f 2 μ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr h0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal h0.le,← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ h0.ne',ENNReal.rpow_one,
      h₂,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with x hx
    have hx' : ‖f x‖ₑ ≤ ENNReal.ofReal M := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
    calc ‖f x‖ₑ ^ r = ‖f x‖ₑ ^ (r - 2) * ‖f x‖ₑ ^ (2:ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]
          congr 1
          ring
      _ ≤ _ := by
          rw [← ENNReal.ofReal_rpow_of_nonneg hM (by linarith)]
          gcongr
  refine ⟨⟨hf.1,?_⟩,hb⟩
  have ht : eLpNorm f (ENNReal.ofReal r) μ ^ r < ⊤ :=
    hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hf.2))
  exact (ENNReal.rpow_lt_top_iff_of_pos h0).mp ht

/-- Equality at exponent two, with the factor of exponent zero equal to one. -/
theorem bounded_two (f : X → E) (M : ℝ) : eLpNorm f (ENNReal.ofReal 2) μ ^ (2:ℝ) =
    ENNReal.ofReal (M ^ ((2:ℝ) - 2)) * eLpNorm f 2 μ ^ 2 := by
  rw [sub_self,Real.rpow_zero,ENNReal.ofReal_one,one_mul,ENNReal.ofReal_ofNat,ENNReal.rpow_ofNat]

/-- The essential supremum is a majorant when it is finite. -/
theorem bounded_top (h : eLpNorm f ⊤ μ < ⊤) : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [eLpNorm_exponent_top] at h ⊢
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono h.ne hx

end Curvature.Aggregation
