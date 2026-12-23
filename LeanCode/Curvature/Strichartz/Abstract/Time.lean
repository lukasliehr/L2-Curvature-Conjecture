import Curvature.Strichartz.Abstract.Setting

/-!
# The bilinear form of the time convolution

An extended form of `sc:strichartz:time-HLS` on the subtype of times, used in Lemma
`st:strichartz-abs-b:adjoint`. Hölder's inequality with the exponents `4/3` and `4` pairs a
measurable profile with its fractional integral. A profile with infinite norm needs no
argument since the constant is positive.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Strichartz.Abstract

variable {I : Set ℝ}

theorem timeAbsolute_measurable (hI : MeasurableSet I) {β : ℝ → ℂ}
    (hβ : AEStronglyMeasurable β (volume.restrict I)) : Measurable (timeAbsolute I β) := by
  have h : AEStronglyMeasurable (I.indicator β) volume :=
    (aestronglyMeasurable_indicator_iff hI).mpr hβ
  have he : timeAbsolute I β = absolute (1/2) (h.mk (I.indicator β)) := by
    rw [← absolute_congr (1/2) h.ae_eq_mk]
    exact funext fun t => (absolute_indicator β hI t).symm
  rw [he]
  exact absolute_measurable _ h.stronglyMeasurable_mk.measurable

theorem time_form (hI : I.OrdConnected) {b : I → ℝ≥0∞} (hb : AEMeasurable b (timeMeasure I)) :
    ∫⁻ t, b t * ∫⁻ s, ENNReal.ofReal (timeKernel t s) * b s ∂timeMeasure I ∂timeMeasure I ≤
      ENNReal.ofReal timeCost *
        ((∫⁻ t, b t ^ (4/3 : ℝ) ∂timeMeasure I) ^ (3/4 : ℝ) *
          (∫⁻ t, b t ^ (4/3 : ℝ) ∂timeMeasure I) ^ (3/4 : ℝ)) := by
  have hm := hI.measurableSet
  have hc : 0 < ENNReal.ofReal timeCost := ENNReal.ofReal_pos.mpr timeCost_pos
  by_cases hB : ∫⁻ t, b t ^ (4/3 : ℝ) ∂timeMeasure I = ⊤
  · rw [hB,ENNReal.top_rpow_of_pos (by norm_num),ENNReal.top_mul_top,ENNReal.mul_top hc.ne']
    exact le_top
  have hf : ∀ᵐ t ∂timeMeasure I, b t ≠ ⊤ := by
    filter_upwards [ae_lt_top' (hb.pow_const (4/3 : ℝ)) hB] with t ht h
    rw [h,ENNReal.top_rpow_of_pos (by norm_num)] at ht
    exact lt_irrefl _ ht
  classical
  let β (s : ℝ) : ℂ := if h : s ∈ I then ((b ⟨s,h⟩).toReal : ℂ) else 0
  have hβ (s : I) : β s = ((b s).toReal : ℂ) := dif_pos s.property
  have hβ' : ∀ᵐ s : I ∂timeMeasure I, ‖β s‖ₑ = b s := by
    filter_upwards [hf] with s hs
    rw [hβ,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hs]
  have h₁ : AEStronglyMeasurable β (volume.restrict I) := by
    refine ((aemeasurable_restrict_iff_comap_subtype hm).mpr ?_).aestronglyMeasurable
    exact (Complex.measurable_ofReal.comp_aemeasurable hb.ennreal_toReal).congr
      (.of_forall fun s => (hβ s).symm)
  have hp : (4/3 : ℝ≥0∞) = ENNReal.ofReal (4/3) := by
    rw [ENNReal.ofReal_div_of_pos three_pos]; norm_num
  have h₂ : ∫⁻ t in I, ‖β t‖ₑ ^ (4/3 : ℝ) = ∫⁻ t, b t ^ (4/3 : ℝ) ∂timeMeasure I := by
    rw [← time_lintegral hm fun t => ‖β t‖ₑ ^ (4/3 : ℝ)]
    exact lintegral_congr_ae (hβ'.mono fun s hs => congrArg (· ^ (4/3 : ℝ)) hs)
  have h₃ : eLpNorm β (4/3) (volume.restrict I) =
      (∫⁻ t, b t ^ (4/3 : ℝ) ∂timeMeasure I) ^ (3/4 : ℝ) := by
    rw [hp,finite_norm (by norm_num),h₂]
    norm_num
  have h₄ : MemLp β (4/3) (volume.restrict I) :=
    ⟨h₁,h₃ ▸ ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB⟩
  obtain ⟨ha,-,-,hn⟩ := time_hls hI h₄
  have h₅ (t : ℝ) : ∫⁻ s, ENNReal.ofReal (timeKernel t s) * b s ∂timeMeasure I =
      timeAbsolute I β t := by
    rw [timeAbsolute,← time_lintegral hm fun s => ENNReal.ofReal (timeKernel t s) * ‖β s‖ₑ]
    exact lintegral_congr_ae (hβ'.mono fun s hs => congrArg (_ * ·) hs.symm)
  have h₆ : (∫⁻ t in I, timeAbsolute I β t ^ (4:ℝ)) ^ (1/4 : ℝ) =
      eLpNorm (fun t => (timeAbsolute I β t).toReal) 4 (volume.restrict I) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal four_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat]
    refine congrArg (· ^ (1/4 : ℝ)) (lintegral_congr_ae ?_)
    filter_upwards [ha] with t ht
    rw [← ofReal_norm,Real.norm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ht.ne]
  have h₇ := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I)
    (Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩ : Real.HolderConjugate (4/3) 4)
    h₁.enorm (timeAbsolute_measurable hm h₁).aemeasurable
  have h₈ : ∫⁻ t, b t * ∫⁻ s, ENNReal.ofReal (timeKernel t s) * b s ∂timeMeasure I
      ∂timeMeasure I = ∫⁻ t in I, ((fun t => ‖β t‖ₑ) * timeAbsolute I β) t := by
    rw [← time_lintegral hm]
    refine lintegral_congr_ae (hβ'.mono fun t ht => ?_)
    exact congrArg₂ (· * ·) ht.symm (h₅ t)
  rw [h₈]
  refine h₇.trans ?_
  rw [h₂,h₆,(by norm_num : (1:ℝ)/(4/3) = 3/4)]
  refine (mul_le_mul_right hn _).trans (le_of_eq ?_)
  rw [h₃]
  ring

end Curvature.Strichartz.Abstract
