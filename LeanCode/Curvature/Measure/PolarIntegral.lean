import Curvature.Measure.Polar
import Curvature.Angular.Sphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Three-dimensional polar integrals

Part 3, Lemma 11.7 (`st:fm011-1:polar`). Use the angular measure of
Lemma 80.58. Its total mass in extended reals is
`Curvature.Angular.sphere_mass_ennreal`.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Curvature

open Angular

theorem measurePreserving_polar_three :
    MeasurePreserving (fun p : Ioi (0 : ℝ) × Sphere ↦ p.1.val • (p.2 : Space))
      ((Measure.volumeIoiPow 2).prod σ) volume := by
  simpa only [Space, finrank_euclideanSpace_fin, show 3 - 1 = 2 from rfl, σ] using
    measurePreserving_polar Space

theorem polar_preimage_null {N : Set Space} (hN : volume N = 0) :
    (Measure.volumeIoiPow 2).prod σ
      {p : Ioi (0 : ℝ) × Sphere | p.1.val • (p.2 : Space) ∈ N} = 0 :=
  measurePreserving_polar_three.preimage_null hN

theorem lintegral_polar_three {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y) = ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * ∫⁻ w, f (r • (w : Space)) ∂σ := by
  have hp := measurePreserving_polar_three
  have hm := hf.comp hp.measurable
  rw [← hp.lintegral_comp hf]
  have h := lintegral_prod (μ := Measure.volumeIoiPow 2) (ν := σ) _ hm.aemeasurable
  refine h.trans ?_
  have hi := hm.lintegral_prod_right' (ν := σ)
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hi,
    ← lintegral_subtype_comap measurableSet_Ioi]
  rfl

theorem integral_polar_three {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Space → G} (hf : Integrable f volume) :
    (∫ y, f y) = ∫ r in Ioi (0 : ℝ), r ^ 2 • ∫ w, f (r • (w : Space)) ∂σ := by
  have hp := measurePreserving_polar_three
  have hi := hp.integrable_comp_of_integrable hf
  have hF := integral_map hp.aemeasurable (f := f)
    (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hp.map_eq] at hF
  refine hF.trans ((integral_prod _ hi).trans ?_)
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (by exact .of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_subtype_comap measurableSet_Ioi]
  apply integral_congr_ae
  exact .of_forall fun r ↦ by
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (sq_nonneg _)]

end Curvature
