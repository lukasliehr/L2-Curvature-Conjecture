import Curvature.AngularCutoff.Holder
import Curvature.Optical.Lapse.Interpolation

/-!
# Integral norm bounds

Remark `st:x3-116:bg-norms` and Lemma `st:xb-117:holder-product`: Hölder's
inequality for extended integrals and for products of magnitudes, the triangle
inequality, and the interpolation of two finite norms. The interpolation
includes the two endpoint weights, where the exponent is the one of the
remaining norm. Exponents may be infinite.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.AngularCutoff.Norms

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]

/-- Hölder's inequality for extended nonnegative integrals. The second exponent
is also greater than one, by the reciprocal identity. -/
theorem holder {a b : ℝ} (ha : 1 < a) (h : 1 / a + 1 / b = 1) {u v : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    ∫⁻ x, u x * v x ∂μ ≤ (∫⁻ x, u x ^ a ∂μ) ^ (1 / a) * (∫⁻ x, v x ^ b ∂μ) ^ (1 / b) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.holderConjugate_iff.mpr
    ⟨ha, by simpa only [one_div] using h⟩) hu hv

/-- The triangle inequality for extended norms, and for real norms when they are finite. -/
theorem triangle {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : X → E} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) p μ ≤ eLpNorm f p μ + eLpNorm g p μ ∧
    (eLpNorm f p μ < ⊤ → eLpNorm g p μ < ⊤ → MemLp (f + g) p μ ∧
      (eLpNorm (f + g) p μ).toReal ≤ (eLpNorm f p μ).toReal + (eLpNorm g p μ).toReal) := by
  have h := eLpNorm_add_le hf hg hp
  refine ⟨h, fun h₁ h₂ => ⟨⟨hf.add hg, h.trans_lt (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)⟩, ?_⟩⟩
  rw [← ENNReal.toReal_add h₁.ne h₂.ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩).ne h

/-- Interpolation of two finite norms for a weight in `[0,1]`. -/
theorem interpolation {p p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h : ENNReal.ofReal θ / p₀ + ENNReal.ofReal (1 - θ) / p₁ = p⁻¹) {f : X → E}
    (hf : AEStronglyMeasurable f μ) (h₀ : eLpNorm f p₀ μ < ⊤) (h₁ : eLpNorm f p₁ μ < ⊤) :
    MemLp f p μ ∧
    (eLpNorm f p μ).toReal ≤
      (eLpNorm f p₀ μ).toReal ^ θ * (eLpNorm f p₁ μ).toReal ^ (1 - θ) ∧
    (θ = 0 → p = p₁) ∧ (θ = 1 → p = p₀) := by
  have e₀ (he : θ = 0) : p = p₁ := by
    rw [he, ENNReal.ofReal_zero, ENNReal.zero_div, zero_add, sub_zero, ENNReal.ofReal_one,
      one_div] at h
    exact (inv_injective h).symm
  have e₁ (he : θ = 1) : p = p₀ := by
    rw [he, sub_self, ENNReal.ofReal_zero, ENNReal.zero_div, add_zero, ENNReal.ofReal_one,
      one_div] at h
    exact (inv_injective h).symm
  suffices H : MemLp f p μ ∧ (eLpNorm f p μ).toReal ≤
      (eLpNorm f p₀ μ).toReal ^ θ * (eLpNorm f p₁ μ).toReal ^ (1 - θ) from
    ⟨H.1, H.2, e₀, e₁⟩
  rcases hθ.1.eq_or_lt with hz | hz
  · rw [e₀ hz.symm, ← hz]
    exact ⟨⟨hf, h₁⟩, by simp⟩
  rcases hθ.2.eq_or_lt with ho | ho
  · rw [e₁ ho, ho]
    exact ⟨⟨hf, h₀⟩, by simp⟩
  have H := Optical.Lapse.interpolation (θ := 1 - θ) hf h₀ h₁ ⟨sub_pos.mpr ho, sub_lt_self 1 hz⟩
    (by rwa [sub_sub_cancel])
  simp only [← toReal_eLpNorm hf, sub_sub_cancel] at H
  exact H

/-- Hölder's inequality for the product of two nonnegative real functions. -/
theorem magnitudes {p q r : ℝ≥0∞} (h : p⁻¹ + q⁻¹ = r⁻¹) {f g : X → ℝ} (hf : MemLp f p μ)
    (hg : MemLp g q μ) :
    MemLp (fun x => f x * g x) r μ ∧
    (eLpNorm (fun x => f x * g x) r μ).toReal ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal :=
  ⟨(Holder.product h hf hg).1, (Holder.product h hf hg).2.2⟩

/-- The norms are the root of the power integral for a finite exponent and the
essential supremum for the infinite exponent. -/
theorem formulas (f : X → E) :
    (∀ p : ℝ, 0 < p → eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p)) ∧
    eLpNorm f ⊤ μ = essSup (fun x => ‖f x‖ₑ) μ := by
  refine ⟨fun p hp => ?_, eLpNorm_exponent_top⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]

end Curvature.AngularCutoff.Norms
