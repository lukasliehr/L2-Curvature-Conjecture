import Curvature.ProductSlab.Arrays
import Curvature.ProductSlab.MeasureBounds

/-!
# Products in mixed norms on a cut

For `st:fd156-1:first` and the later energy estimates on the product. Since `n ≤ 1` and the time
interval has length at most one, a volume norm is bounded by the mixed norm with the same
exponents and by the supremum of the slice norms. Hölder on each slice gives the bound of a
product by the time norm of one factor and the supremum of the other.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ}

namespace Framed

section Time

variable {W : Window S} {F G : W.J → ℝ≥0∞} {P : ℝ≥0∞}

theorem timeNorm_mono (h : ∀ t, F t ≤ G t) : timeNorm W P F ≤ timeNorm W P G :=
  eLpNorm_mono_enorm h

/-- On an interval of length at most one the norms in time are at most the supremum. -/
theorem timeNorm_le (hS : S ≤ 1) {B : ℝ≥0∞} (h : ∀ t, F t ≤ B) : timeNorm W P F ≤ B := by
  rcases eq_or_ne P 0 with rfl | h₀
  · rw [timeNorm,eLpNorm_exponent_zero]
    exact zero_le
  rcases eq_or_ne P ⊤ with rfl | h₁
  · rw [timeNorm,eLpNorm_exponent_top]
    exact essSup_le_of_ae_le _ (.of_forall h)
  · rw [timeNorm,eLpNorm_eq_lintegral_rpow_enorm_toReal h₀ h₁]
    have hP := ENNReal.toReal_pos h₀ h₁
    calc (∫⁻ t, ‖F t‖ₑ ^ P.toReal ∂volume.comap Subtype.val) ^ (1 / P.toReal)
      _ ≤ (∫⁻ _ : W.J, B ^ P.toReal ∂W.dt) ^ (1 / P.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun t => ENNReal.rpow_le_rpow (h t) hP.le)
          (by positivity)
      _ ≤ (B ^ P.toReal) ^ (1 / P.toReal) := by
        rw [lintegral_const]
        exact ENNReal.rpow_le_rpow (mul_le_of_le_one_right' (W.length_le_one hS)) (by positivity)
      _ = B := by rw [← ENNReal.rpow_mul,mul_one_div_cancel hP.ne',ENNReal.rpow_one]

theorem timeNorm_mul (hF : Measurable F) (h₀ : P ≠ 0) (h₁ : P ≠ ⊤) (B : ℝ≥0∞) :
    timeNorm W P (fun t => F t * B) = timeNorm W P F * B := by
  have hP := ENNReal.toReal_pos h₀ h₁
  simp only [timeNorm,eLpNorm_eq_lintegral_rpow_enorm_toReal h₀ h₁,enorm_eq_self,
    ENNReal.mul_rpow_of_nonneg _ _ hP.le]
  rw [lintegral_mul_const _ (hF.pow_const _),ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul,mul_one_div_cancel hP.ne',ENNReal.rpow_one]

theorem timeNorm_add (hF : Measurable F) (hG : Measurable G) (hP : 1 ≤ P) :
    timeNorm W P (fun t => F t + G t) ≤ timeNorm W P F + timeNorm W P G :=
  eLpNorm_add_le hF.aestronglyMeasurable hG.aestronglyMeasurable hP

end Time

variable (D : Framed S) (W : Window S) (hn : ∀ q, D.n W q ≤ 1) {P p q : ℝ≥0∞}
include hn

/-- A volume norm is at most the mixed norm with equal exponents. -/
theorem total_le_mixed {V : Type*} [ENorm V] {U : W.J × Space → V}
    (hU : Measurable fun q => ‖U q‖ₑ) (h₀ : P ≠ 0) (h₁ : P ≠ ⊤) :
    D.total W P U ≤ D.mixed W P P U := by
  have hP := ENNReal.toReal_pos h₀ h₁
  rw [total,mixed,timeNorm,eLpNorm_eq_lintegral_rpow_enorm_toReal h₀ h₁,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h₀ h₁]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [D.lintegral_vol W (hU.pow_const _)]
  refine lintegral_mono fun r => ?_
  rw [enorm_eq_self,Framed.norm,eLpNorm_eq_lintegral_rpow_enorm_toReal h₀ h₁,← ENNReal.rpow_mul,
    one_div_mul_cancel hP.ne',ENNReal.rpow_one]
  exact lintegral_mono fun x => mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (hn _))

theorem total_le {V : Type*} [ENorm V] {U : W.J × Space → V}
    (hU : Measurable fun q => ‖U q‖ₑ) (h₀ : P ≠ 0) (h₁ : P ≠ ⊤) {B : ℝ≥0∞}
    (h : ∀ t, D.norm W P U t ≤ B) : D.total W P U ≤ B :=
  (D.total_le_mixed W hn hU h₀ h₁).trans (timeNorm_le D.le_one h)

/-- Hölder on the slices with the time norm on the first factor. -/
theorem total_product {u v : W.J × Space → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h₀ : P ≠ 0) (h₁ : P ≠ ⊤) (hp : 1 ≤ p) (he : P⁻¹ = p⁻¹ + q⁻¹) {B : ℝ≥0∞}
    (h : ∀ t, D.norm W q v t ≤ B) :
    D.total W P (fun z => u z * v z) ≤ D.mixed W P p u * B := by
  refine (D.total_le_mixed W hn (hu.mul hv).enorm.measurable h₀ h₁).trans ?_
  rw [mixed,mixed,← timeNorm_mul (D.slice_sup W hu hp).1 h₀ h₁]
  refine timeNorm_mono fun t => ?_
  have hr : Continuous fun x : Space => (t,x) := continuous_const.prodMk continuous_id
  exact (Background.holder he (hu.comp hr).aestronglyMeasurable
    (hv.comp hr).aestronglyMeasurable).trans (mul_le_mul_right (h t) _)

/-- Hölder on the slices with suprema of both factors. -/
theorem total_product_sup {u v : W.J × Space → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h₀ : P ≠ 0) (h₁ : P ≠ ⊤) (he : P⁻¹ = p⁻¹ + q⁻¹) {B₁ B₂ : ℝ≥0∞}
    (h₂ : ∀ t, D.norm W p u t ≤ B₁) (h₃ : ∀ t, D.norm W q v t ≤ B₂) :
    D.total W P (fun z => u z * v z) ≤ B₁ * B₂ := by
  refine D.total_le W hn (hu.mul hv).enorm.measurable h₀ h₁ fun t => ?_
  have hr : Continuous fun x : Space => (t,x) := continuous_const.prodMk continuous_id
  exact (Background.holder he (hu.comp hr).aestronglyMeasurable
    (hv.comp hr).aestronglyMeasurable).trans (mul_le_mul' (h₂ t) (h₃ t))

end Framed
end Curvature.ProductSlab
