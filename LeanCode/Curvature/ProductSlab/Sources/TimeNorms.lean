import Curvature.Initial.RowHolder
import Curvature.Strategy.Norms

/-!
# Hölder and Minkowski inequalities for extended time functions

For `st:fd158-1:mixed`. Slice norms are functions with values in `[0,∞]`. The inequalities hold for
such functions without finiteness. The norm of a section for a measure with a positive density is a
measurable function of the parameter, for every exponent.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.ProductSlab.TimeNorms

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {F G H : Y → ℝ≥0∞} {p q r : ℝ≥0∞}

/-- A constant factor with values in `[0,∞]`. -/
theorem const_mul (hG : AEMeasurable G ν) (hq : q ≠ 0) (c : ℝ≥0∞) :
    eLpNorm (fun t => c * G t) q ν = c * eLpNorm G q ν := by
  rcases eq_or_ne q ⊤ with rfl | hq'
  · simp only [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,enorm_eq_self]
    exact ENNReal.essSup_const_mul
  · have h₀ : 0 < q.toReal := ENNReal.toReal_pos hq hq'
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq',eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq']
    simp only [enorm_eq_self,ENNReal.mul_rpow_of_nonneg _ _ h₀.le]
    rw [lintegral_const_mul'' _ (hG.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr h₀.le),← ENNReal.rpow_mul,
      mul_one_div_cancel h₀.ne',ENNReal.rpow_one]

theorem mono (h : ∀ᵐ t ∂ν, F t ≤ G t) : eLpNorm F p ν ≤ eLpNorm G p ν :=
  eLpNorm_mono_enorm_ae (h.mono fun t ht => by simpa only [enorm_eq_self] using ht)

private theorem top_left (hG : AEMeasurable G ν) (hq : q ≠ 0) (h : ∀ᵐ t ∂ν, H t ≤ F t * G t) :
    eLpNorm H q ν ≤ eLpNorm F ⊤ ν * eLpNorm G q ν := by
  rw [← const_mul hG hq]
  refine mono ?_
  filter_upwards [h,ENNReal.ae_le_essSup F] with t h₁ h₂
  refine h₁.trans (mul_le_mul_left ?_ _)
  simpa only [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,enorm_eq_self] using h₂

/-- Hölder's inequality for functions with values in `[0,∞]`. -/
theorem holder (hF : AEMeasurable F ν) (hG : AEMeasurable G ν) (hp : p ≠ 0) (hq : q ≠ 0)
    (he : p⁻¹ + q⁻¹ = r⁻¹) (h : ∀ᵐ t ∂ν, H t ≤ F t * G t) :
    eLpNorm H r ν ≤ eLpNorm F p ν * eLpNorm G q ν := by
  rcases eq_or_ne p ⊤ with rfl | hp'
  · rw [ENNReal.inv_top,zero_add,inv_inj] at he
    exact he ▸ top_left hG hq h
  rcases eq_or_ne q ⊤ with rfl | hq'
  · rw [ENNReal.inv_top,add_zero,inv_inj] at he
    subst he
    rw [mul_comm]
    exact top_left hF hp (h.mono fun t ht => ht.trans_eq (mul_comm _ _))
  have hp₀ := ENNReal.toReal_pos hp hp'
  have hq₀ := ENNReal.toReal_pos hq hq'
  have hr : r ≠ 0 := fun h => by
    rw [h,ENNReal.inv_zero] at he
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hp,ENNReal.inv_ne_top.mpr hq⟩ he
  have hr' : r ≠ ⊤ := fun h => by
    rw [h,ENNReal.inv_top,add_eq_zero,ENNReal.inv_eq_zero] at he
    exact hp' he.1
  have hr₀ := ENNReal.toReal_pos hr hr'
  have he' : 1/r.toReal = 1/p.toReal + 1/q.toReal := by
    have h₁ := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp) (ENNReal.inv_ne_top.mpr hq),
      ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_inv] at h₁
    simp only [one_div,h₁]
  have hlt : r.toReal < p.toReal := by
    refine (one_div_lt_one_div hp₀ hr₀).mp ?_
    rw [he']
    exact lt_add_of_pos_right _ (one_div_pos.mpr hq₀)
  have hb := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hr₀ hlt he' ν hF hG
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr hr',eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq']
  simp only [enorm_eq_self]
  exact (ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun t ht =>
    ENNReal.rpow_le_rpow ht hr₀.le)) (one_div_nonneg.mpr hr₀.le)).trans hb

/-- Minkowski's inequality for functions with values in `[0,∞]`. -/
theorem sum_le {κ : Type*} [Fintype κ] {F : κ → Y → ℝ≥0∞} (hF : ∀ j, AEMeasurable (F j) ν)
    (hp : 1 ≤ p) (h : ∀ᵐ t ∂ν, H t ≤ ∑ j, F j t) : eLpNorm H p ν ≤ ∑ j, eLpNorm (F j) p ν := by
  refine (mono (G := ∑ j, F j) (h.mono fun t ht => ht.trans_eq (Finset.sum_apply _ _ _).symm)).trans
    (eLpNorm_sum_le (fun j _ => (hF j).aestronglyMeasurable) hp)

/-- The norm for a positive density at the exponent `∞`. -/
theorem top_density {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ} (hρ : Measurable ρ)
    (hρ₀ : ∀ x, 0 < ρ x) (f : X → ℝ) :
    eLpNorm f ⊤ (μ.withDensity fun x => ENNReal.ofReal (ρ x)) = eLpNorm f ⊤ μ := by
  simp only [eLpNorm_exponent_top]
  exact le_antisymm (eLpNormEssSup_mono_measure _ (withDensity_absolutelyContinuous _ _))
    (eLpNormEssSup_mono_measure _ (withDensity_absolutelyContinuous'
      hρ.ennreal_ofReal.aemeasurable (.of_forall fun x => (ENNReal.ofReal_pos.mpr (hρ₀ x)).ne')))

/-- The slice norms for a measurable positive density are measurable, for every exponent. -/
theorem measurable_density {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {ρ F : Y × X → ℝ} (hρ : Measurable ρ) (hρ₀ : ∀ z, 0 < ρ z) (hF : Measurable F) (p : ℝ≥0∞) :
    Measurable fun t => eLpNorm (fun x => F (t,x)) p
      (μ.withDensity fun x => ENNReal.ofReal (ρ (t,x))) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [eLpNorm_exponent_zero]
    exact measurable_const
  rcases eq_or_ne p ⊤ with rfl | hp'
  · refine Eq.subst (motive := Measurable) (funext fun t => ?_)
      (Strategy.measurable_section_norm (ν := μ) hF ⊤)
    exact (top_density (hρ.comp measurable_prodMk_left) (fun x => hρ₀ (t,x)) _).symm
  · have h : Measurable fun z : Y × X => ENNReal.ofReal (ρ z) * ‖F z‖ₑ ^ p.toReal :=
      hρ.ennreal_ofReal.mul (hF.enorm.pow_const _)
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp']
    refine Measurable.pow_const ?_ _
    refine (Eq.subst (motive := Measurable) ?_ (h.lintegral_prod_right' (ν := μ)))
    exact funext fun t => (lintegral_withDensity_eq_lintegral_mul μ
      (hρ.comp measurable_prodMk_left).ennreal_ofReal
      ((hF.comp measurable_prodMk_left).enorm.pow_const _)).symm

end Curvature.ProductSlab.TimeNorms
