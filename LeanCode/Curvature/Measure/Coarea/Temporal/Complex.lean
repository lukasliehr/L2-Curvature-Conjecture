import Curvature.Measure.Coarea.Temporal.Measures
import Curvature.Measure.Coarea.Integrals

/-!
# Complex integrals in a Borel family of measures

Derive the complex identity from a nonnegative disintegration, keeping
the convention of `st:coarea:conventions` (C3). In particular the
absolute-integrability set is Borel and the exceptional sections have
assigned value zero.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {κ : X → Measure Y}
    (hk : ∀ f : Y → ℝ≥0∞, Measurable f → Measurable (fun x => ∫⁻ y, f y ∂κ x))
    (hd : ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y, f y ∂ν) = ∫⁻ x, ∫⁻ y, f y ∂κ x ∂μ)

include hk hd

private theorem toReal_sections {f : Y → ℝ} (hf : Measurable f) (hi : Integrable f ν) :
    let F (x) := (∫⁻ y, ENNReal.ofReal (f y) ∂κ x).toReal
    Integrable F μ ∧ (∫⁻ y, ENNReal.ofReal (f y) ∂ν).toReal = ∫ x, F x ∂μ := by
  intro F
  have hm := hk _ hf.ennreal_ofReal
  have h := hi.lintegral_lt_top
  rw [hd _ hf.ennreal_ofReal] at h ⊢
  exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable h.ne,
    (integral_toReal hm.aemeasurable (ae_lt_top hm h.ne)).symm⟩

theorem real_sections {f : Y → ℝ} (hf : Measurable f) (hi : Integrable f ν) :
    Integrable (fun x => ∫ y, f y ∂κ x) μ ∧
      (∫ y, f y ∂ν) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  let G (f : Y → ℝ) (x : X) := (∫⁻ y, ENNReal.ofReal (f y) ∂κ x).toReal
  obtain ⟨hp,he⟩ := toReal_sections hk hd hf hi
  obtain ⟨hn,he'⟩ := toReal_sections hk hd hf.neg hi.neg
  have ha := hasFiniteIntegral_iff_enorm.mp hi.2
  rw [hd _ hf.enorm] at ha
  have hc : (fun x => G f x - G (-f) x) =ᵐ[μ] fun x => ∫ y, f y ∂κ x := by
    filter_upwards [ae_lt_top (hk _ hf.enorm) ha.ne] with x hx
    have hu : Integrable f (κ x) := ⟨hf.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr hx⟩
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu).symm
  refine ⟨(hp.sub hn).congr hc,?_⟩
  rw [← integral_congr_ae hc,integral_sub hp hn,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    he]
  exact congrArg (_ - ·) he'

theorem complex_sections {f : Y → ℂ} (hf : Measurable f) (hi : Integrable f ν) :
    MeasurableSet (finiteSections κ f) ∧ (∀ᵐ x ∂μ, x ∈ finiteSections κ f) ∧
    Measurable (sectionIntegral κ f) ∧ Integrable (sectionIntegral κ f) μ ∧
    (∫ y, f y ∂ν) = ∫ x, sectionIntegral κ f x ∂μ := by
  obtain ⟨hs,hm⟩ := measurable_sections hf hk
  have ha := ae_finiteSections hf hi hk hd
  let R (x) := ∫ y, (f y).re ∂κ x
  let C (x) := ∫ y, (f y).im ∂κ x
  obtain ⟨hr,her⟩ := real_sections hk hd (Complex.continuous_re.measurable.comp hf) hi.re
  obtain ⟨hc,hec⟩ := real_sections hk hd (Complex.continuous_im.measurable.comp hf) hi.im
  have he : (fun x => (R x : ℂ) + (C x : ℂ) * Complex.I) =ᵐ[μ] sectionIntegral κ f := by
    filter_upwards [ha] with x hx
    have H := (mem_finiteSections hf x).mp hx
    rw [sectionIntegral_eq hf]
    have hR : R x = (∫ y, f y ∂κ x).re := integral_re H
    have hC : C x = (∫ y, f y ∂κ x).im := integral_im H
    rw [hR,hC,Complex.re_add_im]
  have hR : Integrable (fun x => (R x : ℂ)) μ := hr.ofReal
  have hC : Integrable (fun x => (C x : ℂ) * Complex.I) μ := hc.ofReal.mul_const _
  refine ⟨hs,ha,hm,(hR.add hC).congr he,?_⟩
  rw [← integral_congr_ae he,integral_add hR hC,integral_mul_const,
    integral_complex_ofReal,integral_complex_ofReal]
  have hr' : (∫ x, R x ∂μ) = (∫ y, f y ∂ν).re := her.symm.trans (integral_re hi)
  have hc' : (∫ x, C x ∂μ) = (∫ y, f y ∂ν).im := hec.symm.trans (integral_im hi)
  rw [hr',hc',Complex.re_add_im]

end Curvature.Coarea
