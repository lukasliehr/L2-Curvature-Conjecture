import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Hölder inequalities for extended nonnegative lengths

Part 2, Lemma 9.3 (`st:common:extended-holder`) and Part 3, Lemma 11.3
(`st:xb-011:holder`). Exponents and the scaling constant may be zero
or infinite. Positivity assumptions are used only for the finite power
formula and the conversion from real exponents.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Curvature

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ≥0∞} {p q r : ℝ≥0∞}

theorem extended_norm_finite (f : X → ℝ≥0∞) (μ : Measure X) (hp : 0 < p.toReal) :
    eLpNorm f p μ = (∫⁻ x, (f x) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  obtain ⟨hl, hu⟩ := ENNReal.toReal_pos_iff.mp hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hl.ne' hu.ne]
  simp only [enorm_eq_self]

theorem extended_norm_top (f : X → ℝ≥0∞) (μ : Measure X) : eLpNorm f ⊤ μ = essSup f μ := by
  rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
  simp only [enorm_eq_self]

theorem extended_norm_scale (hf : AEMeasurable f μ) (a p : ℝ≥0∞) :
    eLpNorm (fun x ↦ a * f x) p μ = a * eLpNorm f p μ := by
  rcases ENNReal.trichotomy p with rfl | rfl | hp
  · simp
  · rw [extended_norm_top, extended_norm_top, ENNReal.essSup_const_mul]
  · rw [extended_norm_finite _ _ hp, extended_norm_finite _ _ hp]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    rw [lintegral_const_mul'' _ (hf.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      one_div, ENNReal.rpow_rpow_inv hp.ne']

private theorem extended_norm_product_top (hg : AEMeasurable g μ) (f : X → ℝ≥0∞) (q : ℝ≥0∞) :
    eLpNorm (f*g) q μ ≤ eLpNorm f ⊤ μ * eLpNorm g q μ := by
  rw [extended_norm_top, ← extended_norm_scale hg]
  apply eLpNorm_mono_enorm_ae
  filter_upwards [ENNReal.ae_le_essSup (μ := μ) f] with x hx
  simp only [enorm_eq_self, Pi.mul_apply]
  exact mul_le_mul_left hx _

theorem extended_norm_product (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h : p⁻¹ + q⁻¹ = r⁻¹) : eLpNorm (f*g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  by_cases hr : r = 0
  · simp [hr]
  have hp₀ : p ≠ 0 := by intro he; exact hr (by simpa [he] using h.symm)
  have hq₀ : q ≠ 0 := by intro he; exact hr (by simpa [he] using h.symm)
  rcases ENNReal.trichotomy p with he | rfl | hp
  · exact (hp₀ he).elim
  · have he : q = r := by simpa using h
    subst r
    exact extended_norm_product_top hg f q
  rcases ENNReal.trichotomy q with he | rfl | hq
  · exact (hq₀ he).elim
  · have he : p = r := by simpa using h
    subst r
    rw [mul_comm f, mul_comm (eLpNorm f p μ)]
    exact extended_norm_product_top hf g p
  have he : 1 / r.toReal = 1 / p.toReal + 1 / q.toReal := by
    have hh := congrArg ENNReal.toReal h.symm
    rw [ENNReal.toReal_add (by simpa using hp₀) (by simpa using hq₀)] at hh
    simpa only [one_div, ENNReal.toReal_inv] using hh
  have hr' : 0 < r.toReal := one_div_pos.mp (by rw [he]; positivity)
  have hrp : r.toReal < p.toReal :=
    lt_of_one_div_lt_one_div hp (by rw [he]; exact lt_add_of_pos_right _ (by positivity))
  rw [extended_norm_finite _ _ hr', extended_norm_finite _ _ hp, extended_norm_finite _ _ hq]
  exact ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hr' hrp he μ hf hg

theorem extended_holder (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (a : ℝ≥0∞) (h : p⁻¹ + q⁻¹ = r⁻¹) :
    eLpNorm (fun x ↦ a * f x) p μ = a * eLpNorm f p μ ∧
    eLpNorm (f*g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ :=
  ⟨extended_norm_scale hf a p, extended_norm_product hf hg h⟩

theorem extended_norm_real (f : X → ℝ≥0∞) (μ : Measure X) {s : ℝ} (hs : 0 < s) :
    eLpNorm f (ENNReal.ofReal s) μ = (∫⁻ x, (f x) ^ s ∂μ) ^ (1 / s) := by
  rw [extended_norm_finite _ _ (by rwa [ENNReal.toReal_ofReal hs.le]), ENNReal.toReal_ofReal hs.le]

theorem holder_extended_real (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {s p q : ℝ} (hs : 1 ≤ s) (hp : s < p) (hq : s < q) (he : s/p + s/q = 1)
    (hfp : eLpNorm f (ENNReal.ofReal p) μ < ⊤)
    (hgq : eLpNorm g (ENNReal.ofReal q) μ < ⊤) :
    AEMeasurable (f*g) μ ∧
    eLpNorm (f*g) (ENNReal.ofReal s) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ ∧
    eLpNorm (f*g) (ENNReal.ofReal s) μ < ⊤ := by
  have hs₀ := zero_lt_one.trans_le hs
  have hp₀ := hs₀.trans hp
  have hq₀ := hs₀.trans hq
  have hh : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ = (ENNReal.ofReal s)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hp₀, ← ENNReal.ofReal_inv_of_pos hq₀,
      ← ENNReal.ofReal_inv_of_pos hs₀, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    apply mul_left_cancel₀ hs₀.ne'
    rw [mul_add, mul_inv_cancel₀ hs₀.ne', ← div_eq_mul_inv, ← div_eq_mul_inv, he]
  have h := extended_norm_product hf hg hh
  exact ⟨hf.mul hg, h, h.trans_lt (ENNReal.mul_lt_top hfp hgq)⟩

theorem holder_extended_endpoint (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {s : ℝ≥0∞} (hfs : eLpNorm f s μ < ⊤) (hgt : eLpNorm g ⊤ μ < ⊤) :
    AEMeasurable (f*g) μ ∧ eLpNorm (f*g) s μ ≤ eLpNorm f s μ * eLpNorm g ⊤ μ ∧
      eLpNorm (f*g) s μ < ⊤ := by
  have h := extended_norm_product (p := s) (q := ⊤) (r := s) hf hg (by simp)
  exact ⟨hf.mul hg, h, h.trans_lt (ENNReal.mul_lt_top hfs hgt)⟩

end Curvature
