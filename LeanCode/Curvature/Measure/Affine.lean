import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Affine pushforward of Euclidean volume

Part 1, Lemma 4.9 (`st:xb-004:affine-volume`). The factor for the
pushforward is the reciprocal absolute determinant. The formulas use
the same affine map for both extended and Bochner integrals.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal

namespace Curvature

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (A : E ≃ₗ[ℝ] E) (b : E)

omit [MeasurableSpace E] [BorelSpace E] in
theorem affine_factor_pos : 0 < |A.toLinearMap.det|⁻¹ := by
  have h := A.isUnit_det (finBasis ℝ E) (finBasis ℝ E)
  rw [LinearMap.det_toMatrix] at h
  exact inv_pos.mpr (abs_pos.mpr h.ne_zero)

theorem affine_pushforward :
    μ.map (fun x ↦ A x + b) = ENNReal.ofReal |A.toLinearMap.det|⁻¹ • μ := by
  have hd := abs_pos.mp (inv_pos.mp (affine_factor_pos A))
  have hA := A.toLinearMap.continuous_of_finiteDimensional.measurable
  have hb : Measurable (fun x : E ↦ x + b) := (continuous_id.add continuous_const).measurable
  rw [show (fun x ↦ A x + b) = (fun x : E ↦ x + b) ∘ A.toLinearMap from rfl,
    ← Measure.map_map hb hA, Measure.map_linearMap_addHaar_eq_smul_addHaar μ hd, abs_inv,
    Measure.map_smul, map_add_right_eq_self]

theorem affine_lintegral {h : E → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ x, h (A x + b) ∂μ) = ENNReal.ofReal |A.toLinearMap.det|⁻¹ * ∫⁻ y, h y ∂μ := by
  have hm : Measurable (fun x ↦ A x + b) :=
    (A.toLinearMap.continuous_of_finiteDimensional.add continuous_const).measurable
  rw [← lintegral_map hh hm, affine_pushforward, lintegral_smul_measure]
  rfl

variable {μ} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affine_integrable {h : E → F} (hh : Integrable h μ) :
    Integrable (fun x ↦ h (A x + b)) μ ∧
    (∫ x, h (A x + b) ∂μ) = |A.toLinearMap.det|⁻¹ • ∫ y, h y ∂μ := by
  have hm : Measurable (fun x ↦ A x + b) :=
    (A.toLinearMap.continuous_of_finiteDimensional.add continuous_const).measurable
  have hi : Integrable h (μ.map (fun x ↦ A x + b)) := by
    rw [affine_pushforward]
    exact hh.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hi.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable,
    affine_pushforward, integral_smul_measure, ENNReal.toReal_ofReal (affine_factor_pos A).le]

end Curvature
