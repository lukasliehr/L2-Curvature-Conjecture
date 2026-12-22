import Curvature.Initial.RowHolder
import Curvature.Measure.Dilation
import Curvature.Optical.Lapse.Interpolation

/-!
# Products and interpolation in finite Bochner norms

Part 7, `st:xb-043:finite-holder`, Part 9, `st:xb-086:holder`, and Part 19,
`st:xb-198:interpolation`. The first lemma is stated with the power integrals themselves.
At the ends of an interpolation interval one of the two powers is zero, so the bound is
the remaining norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.FiniteBochner

variable {X E F G : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {f : X → E} {g : X → F}

/-- Finiteness of the power integral is membership in `Lᵖ`. -/
theorem memLp_of_lintegral {p : ℝ} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ⊤) : MemLp f (ENNReal.ofReal p) μ := by
  have hp₀ := zero_lt_one.trans_le hp
  refine ⟨hf, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top).mpr ?_⟩
  rwa [ENNReal.toReal_ofReal hp₀.le]

/-- The norm as the power of an integral. -/
theorem norm_formula {p : ℝ} (hp : 1 ≤ p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ x, ‖f x‖ ^ p ∂μ) ^ (1/p) := by
  have hp₀ := zero_lt_one.trans_le hp
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp₀.le, one_div, ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _

variable {p q r : ℝ}

theorem conjugate (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (h : 1/p + 1/q = 1/r) :
    (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ = (ENNReal.ofReal r)⁻¹ := by
  have hp₀ := zero_lt_one.trans_le hp
  have hq₀ := zero_lt_one.trans_le hq
  have hr₀ := zero_lt_one.trans_le hr
  rw [← ENNReal.ofReal_inv_of_pos hp₀, ← ENNReal.ofReal_inv_of_pos hq₀,
    ← ENNReal.ofReal_inv_of_pos hr₀, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [one_div] at h
  rw [h]

/-- **Lemma `st:xb-043:finite-holder`.** -/
theorem finite_holder {b : E × F → G} (hb : Continuous b) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (h : 1/p + 1/q = 1/r) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h₁ : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ⊤) (h₂ : ∫⁻ x, ‖g x‖ₑ ^ q ∂μ < ⊤) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ᵐ x ∂μ, ‖b (f x,g x)‖ ≤ c * ‖f x‖ * ‖g x‖) :
    MemLp (fun x => b (f x,g x)) (ENNReal.ofReal r) μ ∧
    (∫ x, ‖b (f x,g x)‖ ^ r ∂μ) ^ (1/r) ≤
      c * (∫ x, ‖f x‖ ^ p ∂μ) ^ (1/p) * (∫ x, ‖g x‖ ^ q ∂μ) ^ (1/q) := by
  have mf := memLp_of_lintegral hp hf h₁
  have mg := memLp_of_lintegral hq hg h₂
  obtain ⟨hm,_,_,hn⟩ := holder_of_ae_le_mul (conjugate hp hq hr h) mf mg
    (hb.comp_aestronglyMeasurable (hf.prodMk hg)) hc hd
  refine ⟨hm,?_⟩
  rwa [Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp, norm_formula hr hm, norm_formula hp mf,
    norm_formula hq mg] at hn

/-- The product of nonnegative functions at output exponent one. -/
theorem finite_pairing {f g : X → ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : 1/p + 1/q = 1)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (f₀ : ∀ x, 0 ≤ f x)
    (g₀ : ∀ x, 0 ≤ g x) (h₁ : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ⊤) (h₂ : ∫⁻ x, ‖g x‖ₑ ^ q ∂μ < ⊤) :
    Integrable (fun x => f x * g x) μ ∧
    ∫ x, f x * g x ∂μ ≤ (∫ x, ‖f x‖ ^ p ∂μ) ^ (1/p) * (∫ x, ‖g x‖ ^ q ∂μ) ^ (1/q) := by
  obtain ⟨hm,hb⟩ := finite_holder (r := 1) (b := fun z : ℝ × ℝ => z.1 * z.2) continuous_mul hp hq
    le_rfl (by rwa [div_one]) hf hg h₁ h₂ zero_le_one
    (.of_forall fun x => by rw [norm_mul, one_mul])
  rw [ENNReal.ofReal_one] at hm
  refine ⟨memLp_one_iff_integrable.mp hm, ?_⟩
  simp only [Real.rpow_one, div_one, one_mul] at hb
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun x => ?_))) hb
  exact (Real.norm_of_nonneg (mul_nonneg (f₀ x) (g₀ x))).symm

/-- **Lemma `st:xb-086:holder`(i).** All exponents, infinity included. -/
theorem bochner_holder {b : E × F → G} (hb : Continuous b) {p q r : ℝ≥0∞}
    (h : p⁻¹ + q⁻¹ = r⁻¹) (hf : MemLp f p μ) (hg : MemLp g q μ)
    (hd : ∀ᵐ x ∂μ, ‖b (f x,g x)‖ ≤ ‖f x‖ * ‖g x‖) :
    MemLp (fun x => b (f x,g x)) r μ ∧
    (eLpNorm (fun x => b (f x,g x)) r μ).toReal ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  have H := Initial.RowHolder.holder h hf hg
    (hb.comp_aestronglyMeasurable (hf.1.prodMk hg.1)) hd
  exact ⟨H.1,H.2.2⟩

/-- **Lemma `st:xb-086:holder`(ii).** At `t = 0,1` the right side is a single norm. -/
theorem bochner_interpolation {p₀ p₁ p t : ℝ} (h₀ : 1 ≤ p₀) (h₁ : 1 ≤ p₁) (ht : t ∈ Icc (0:ℝ) 1)
    (h : 1/p = (1-t)/p₀ + t/p₁) (hf : MemLp f (ENNReal.ofReal p₀) μ)
    (hf' : MemLp f (ENNReal.ofReal p₁) μ) :
    MemLp f (ENNReal.ofReal p) μ ∧ (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm f (ENNReal.ofReal p₀) μ).toReal ^ (1-t) *
        (eLpNorm f (ENNReal.ofReal p₁) μ).toReal ^ t := by
  have q₀ := zero_lt_one.trans_le h₀
  have q₁ := zero_lt_one.trans_le h₁
  rcases ht.1.eq_or_lt with rfl | ht₀
  · have he : p = p₀ := by simpa using h
    subst he
    simpa using hf
  rcases ht.2.eq_or_lt with rfl | ht₁
  · have he : p = p₁ := by simpa using h
    subst he
    simpa using hf'
  have hs := sub_pos.mpr ht₁
  have hp : 0 < p := by
    refine one_div_pos.mp ?_
    rw [h]
    positivity
  have H := Optical.Lapse.interpolation (r := ENNReal.ofReal p) hf.1 hf.2 hf'.2 ⟨ht₀,ht₁⟩ (by
    rw [← ENNReal.ofReal_div_of_pos q₀, ← ENNReal.ofReal_div_of_pos q₁,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← h, one_div,
      ENNReal.ofReal_inv_of_pos hp])
  refine ⟨H.1, ?_⟩
  simpa only [toReal_eLpNorm hf.1] using H.2

/-- **Lemma `st:xb-198:interpolation`**, between `L²` and `L^∞`. -/
theorem bounded_interpolation {p : ℝ} (hp : 2 ≤ p) (h₂ : MemLp f 2 μ) (h : MemLp f ⊤ μ) :
    MemLp f (ENNReal.ofReal p) μ ∧ (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm f 2 μ).toReal ^ (2/p) * (eLpNorm f ⊤ μ).toReal ^ (1 - 2/p) := by
  have h₀ : 0 < p := zero_lt_two.trans_le hp
  rcases hp.eq_or_lt with rfl | hp
  · simpa using h₂
  have ht : 2/p ∈ Ioo (0:ℝ) 1 := ⟨by positivity, (div_lt_one h₀).mpr hp⟩
  have H := Optical.Lapse.interpolation (r := ENNReal.ofReal p) h.1 h.2 h₂.2 ht (by
    rw [ENNReal.div_top, zero_add, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by simp),
      ← ENNReal.ofReal_inv_of_pos h₀]
    congr 1
    simp only [OfNat.ofNat]
    field_simp)
  refine ⟨H.1, ?_⟩
  rw [mul_comm]
  simpa only [toReal_eLpNorm h.1] using H.2

/-- **Lemma `st:xb-198:interpolation`**, between `L²` and `L⁶`. -/
theorem six_interpolation {p θ : ℝ} (hp : p ∈ Icc (2:ℝ) 6) (h : 1/p = θ/2 + (1-θ)/6)
    (h₂ : MemLp f 2 μ) (h₆ : MemLp f 6 μ) :
    MemLp f (ENNReal.ofReal p) μ ∧ (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm f 2 μ).toReal ^ θ * (eLpNorm f 6 μ).toReal ^ (1-θ) := by
  have h₀ : 0 < p := zero_lt_two.trans_le hp.1
  have e₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have e₆ : ENNReal.ofReal 6 = 6 := ENNReal.ofReal_ofNat 6
  have ht : 1 - θ ∈ Icc (0:ℝ) 1 := by
    have hl : 1/6 ≤ 1/p := one_div_le_one_div_of_le h₀ hp.2
    have hu : 1/p ≤ 1/2 := one_div_le_one_div_of_le zero_lt_two hp.1
    constructor <;> linarith
  have H := bochner_interpolation (f := f) (μ := μ) (p₀ := 2) (p₁ := 6) (p := p) one_le_two
    (by norm_num) ht (by rw [h]; ring) (e₂ ▸ h₂) (e₆ ▸ h₆)
  rwa [e₂, e₆, sub_sub_cancel] at H

end Curvature.FiniteBochner

namespace Curvature

/-- **Lemma `st:xb-009:lebesgue-substitution`**, the measurability of the image. -/
theorem dilation_measurableSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (b : E) {r : ℝ} (hr : 0 < r) {s : Set E} :
    (MeasurableSet s → MeasurableSet ((fun y => b + r • y) '' s)) ∧
    (NullMeasurableSet s μ → NullMeasurableSet ((fun y => b + r • y) '' s) μ) :=
  ⟨fun hs => (dilationEquiv b hr).measurableSet_image.mpr hs,
    fun hs => (dilationEquivCompletion μ b hr).measurableSet_image.mpr hs⟩

end Curvature
