import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Finite-exponent Hölder for nonnegative functions

Lemma 5.2, `st:xb-005:holder` (part01.tex, lines 7527–7559).
All integrals and sizes are extended, so the estimate also applies before
any application of finiteness.
-/

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Curvature.Weighted

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : X → ℝ≥0∞} {r p q : ℝ}

/-- The extended size of a nonnegative function for a real exponent. -/
def size (μ : Measure X) (p : ℝ) (a : X → ℝ≥0∞) :=
  (∫⁻ x, a x ^ p ∂μ) ^ (1 / p)

/-- The product estimate with no finiteness assumptions on the factors. -/
theorem size_product_le (hr : 1 ≤ r) (hp : r < p) (hq : r < q)
    (he : 1 / r = 1 / p + 1 / q) (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    size μ r (a * b) ≤ size μ p a * size μ q b := by
  have hr' := zero_lt_one.trans_le hr
  have hp' := hr'.trans hp
  have hq' := hr'.trans hq
  have he' : r / p + r / q = 1 := by
    rw [← mul_one_div r p, ← mul_one_div r q, ← mul_add, ← he]
    field_simp
  have h := ENNReal.lintegral_mul_norm_pow_le (ha.pow_const p) (hb.pow_const q)
    (div_nonneg hr'.le hp'.le) (div_nonneg hr'.le hq'.le) he'
  have h' := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / r)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / r),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show r / p * (1 / r) = 1 / p by field_simp,
    show r / q * (1 / r) = 1 / q by field_simp] at h'
  simp only [← ENNReal.rpow_mul, show p * (r / p) = r by field_simp,
    show q * (r / q) = r by field_simp] at h'
  simpa only [size, Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hr'.le] using h'

theorem size_mono (hr : 0 < r) (h : ∀ᵐ x ∂μ, c x ≤ a x) : size μ r c ≤ size μ r a :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun _ hx =>
    ENNReal.rpow_le_rpow hx hr.le)) (by positivity)

/-- The finite conclusion and its version for any dominated length. -/
theorem finite_holder (hr : 1 ≤ r) (hp : r < p) (hq : r < q)
    (he : 1 / r = 1 / p + 1 / q) (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (hpa : size μ p a < ∞) (hqb : size μ q b < ∞) :
    size μ r (a * b) ≤ size μ p a * size μ q b ∧ size μ p a * size μ q b < ∞ ∧
    ∀ c : X → ℝ≥0∞, (∀ᵐ x ∂μ, c x ≤ a x * b x) → size μ r c ≤ size μ p a * size μ q b := by
  have h := size_product_le hr hp hq he ha hb
  exact ⟨h, ENNReal.mul_lt_top hpa hqb, fun _ hc =>
    (size_mono (zero_lt_one.trans_le hr) (a := a * b) hc).trans h⟩

/-- Compatibility with the size of Euclidean arrays. -/
theorem size_enorm {E : Type*} [NormedAddCommGroup E] (μ : Measure X)
    (hp : 0 < p) (f : X → E) :
    size μ p (fun x => ‖f x‖ₑ) = eLpNorm f (ENNReal.ofReal p) μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  rfl

end Curvature.Weighted
