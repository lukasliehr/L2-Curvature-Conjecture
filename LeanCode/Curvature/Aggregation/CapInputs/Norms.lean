import Curvature.Aggregation.IntegralNorms
import Curvature.Measure.ExtendedHolder

/-!
# Hölder's inequality for products, contractions and mixed norms

The second half of item (1) of Remark `st:a17-b2-geometry:background`. The scalar inequality is the
library result, the one for extended nonnegative functions is `st:common:extended-holder`. A
contraction is bounded through two measurable lengths, and a mixed norm by applying the inequality
to the inner and then to the outer variable.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs.Background

variable {Z : Type*} [MeasurableSpace Z] {ϑ : Measure Z} {a b p : ℝ≥0∞}

/-- Hölder's inequality for real or complex functions, with the essential supremum at `∞`. -/
theorem holder_scalar {𝕜 : Type*} [RCLike 𝕜] (h : a⁻¹ + b⁻¹ = p⁻¹) {v w : Z → 𝕜}
    (hv : AEStronglyMeasurable v ϑ) (hw : AEStronglyMeasurable w ϑ) :
    eLpNorm (fun z => v z * w z) p ϑ ≤ eLpNorm v a ϑ * eLpNorm w b ϑ ∧
      (MemLp v a ϑ → MemLp w b ϑ → MemLp (fun z => v z * w z) p ϑ) := by
  haveI : ENNReal.HolderTriple a b p := ⟨h⟩
  have he : (fun z => v z * w z) = v • w := rfl
  rw [he]
  exact ⟨eLpNorm_smul_le_mul_eLpNorm hw hv,fun h1 h2 => h2.smul h1⟩

/-- Hölder's inequality for extended nonnegative functions, with `0 * ∞ = 0`. -/
theorem holder_nonnegative (h : a⁻¹ + b⁻¹ = p⁻¹) {f g : Z → ℝ≥0∞} (hf : AEMeasurable f ϑ)
    (hg : AEMeasurable g ϑ) :
    eLpNorm (fun z => f z * g z) p ϑ ≤ eLpNorm f a ϑ * eLpNorm g b ϑ :=
  extended_norm_product hf hg h

/-- A contraction whose length is bounded by the product of two measurable lengths. -/
theorem holder_contraction (h : a⁻¹ + b⁻¹ = p⁻¹) {G : Type*} [NormedAddCommGroup G] {T : Z → G}
    {f g : Z → ℝ≥0∞} (hf : AEMeasurable f ϑ) (hg : AEMeasurable g ϑ)
    (hT : ∀ᵐ z ∂ϑ, ‖T z‖ₑ ≤ f z * g z) :
    eLpNorm T p ϑ ≤ eLpNorm f a ϑ * eLpNorm g b ϑ :=
  (eLpNorm_mono_enorm_ae (by simpa only [enorm_eq_self] using hT)).trans
    (holder_nonnegative h hf hg)

/-- Hölder's inequality for mixed norms, with `x` as the inner variable. -/
theorem holder_mixed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite μ] {a₁ b₁ p₁ : ℝ≥0∞} (h₁ : a₁⁻¹ + b₁⁻¹ = p₁⁻¹)
    (h : a⁻¹ + b⁻¹ = p⁻¹) (ha : 1 ≤ a₁) (hb : 1 ≤ b₁) {f g : X × Y → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    eLpNorm (fun y => eLpNorm (fun x => f (x,y) * g (x,y)) p₁ μ) p ν ≤
      eLpNorm (fun y => eLpNorm (fun x => f (x,y)) a₁ μ) a ν *
        eLpNorm (fun y => eLpNorm (fun x => g (x,y)) b₁ μ) b ν := by
  refine le_trans (eLpNorm_mono_enorm fun y => ?_) (holder_nonnegative h
    (IntegralNorms.section_measurable hf ha).aemeasurable
    (IntegralNorms.section_measurable hg hb).aemeasurable)
  rw [enorm_eq_self,enorm_eq_self]
  exact holder_nonnegative h₁ (hf.comp measurable_prodMk_right).aemeasurable
    (hg.comp measurable_prodMk_right).aemeasurable

end Curvature.Aggregation.CapInputs.Background
