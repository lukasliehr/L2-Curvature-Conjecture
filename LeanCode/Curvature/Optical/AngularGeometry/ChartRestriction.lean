import Curvature.Optical.AngularGeometry.MixedNorms

/-!
# Restriction of chart magnitudes

`st:fd114-1:restriction`. A set measurable in the completion of `dt dy` has Borel representatives.
The indicators of two representatives agree almost everywhere, so each of the five seminorms of the
restricted magnitude is the same. A time section is null for `dt dy`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Sharp (X time slab)

variable {s : ℝ} {w : ℝ × X → ℝ} {f : ℝ × X → ℝ≥0∞} {D D₁ D₂ : Set (ℝ × X)}

/-- A Borel representative of a set modulo null sets of `dt dy` on `[0,s] × ℝ²`. -/
structure Representative (s : ℝ) (D D' : Set (ℝ × X)) : Prop where
  borel : MeasurableSet D'
  ae_eq : D' =ᵐ[slab s] D

/-- A set measurable in the completion has a Borel representative. -/
theorem Representative.standard (hD : NullMeasurableSet D (slab s)) :
    Representative s D (toMeasurable (slab s) D) :=
  ⟨measurableSet_toMeasurable _ _,hD.toMeasurable_ae_eq⟩

/-- The restricted magnitude is a Borel function. -/
theorem Representative.measurable (h : Representative s D D₁) (hf : Measurable f) :
    Measurable (D₁.indicator f) := hf.indicator h.borel

namespace ChartNorm

variable (N : ChartNorm)

/-- The seminorms of the restricted magnitude do not depend on the representative. -/
theorem restriction_eq (h₁ : Representative s D D₁) (h₂ : Representative s D D₂) :
    N.eval s w (D₁.indicator f) = N.eval s w (D₂.indicator f) :=
  N.congr (indicator_ae_eq_of_ae_eq_set (h₁.ae_eq.trans h₂.ae_eq.symm))

/-- Restriction does not increase the seminorms. -/
theorem restriction_le (D' : Set (ℝ × X)) : N.eval s w (D'.indicator f) ≤ N.eval s w f :=
  N.mono_ae (.of_forall fun _ => indicator_le_self' (fun _ _ => zero_le) _)

theorem restriction_null (h : slab s D = 0) (h₁ : Representative s D D₁) :
    N.eval s w (D₁.indicator f) = 0 := by
  have he : D₁ =ᵐ[slab s] (∅ : Set (ℝ × X)) := h₁.ae_eq.trans (ae_eq_empty.mpr h)
  rw [N.congr (indicator_ae_eq_of_ae_eq_set he),indicator_empty]
  exact N.zero

/-- The restriction to the empty set has seminorm zero. -/
theorem restriction_empty (h : Representative s ∅ D₁) : N.eval s w (D₁.indicator f) = 0 :=
  N.restriction_null measure_empty h

end ChartNorm

/-- A set contained in one time section is null for `dt dy`. -/
theorem section_null {t₀ : ℝ} (hD : D ⊆ {t₀} ×ˢ univ) : slab s D = 0 := by
  refine measure_mono_null hD ?_
  rw [slab,Measure.prod_prod]
  have h : time s {t₀} = 0 := by
    rw [time]
    exact measure_mono_null (fun _ h => h) (Measure.restrict_le_self.absolutelyContinuous
      Real.volume_singleton)
  rw [h,zero_mul]

/-- Sets contained in one time section are measurable in the completion and every restricted
magnitude has seminorm zero. -/
theorem ChartNorm.restriction_section (N : ChartNorm) {t₀ : ℝ} (hD : D ⊆ {t₀} ×ˢ univ) :
    NullMeasurableSet D (slab s) ∧
      ∀ D₁, Representative s D D₁ → N.eval s w (D₁.indicator f) = 0 :=
  ⟨.of_null (section_null hD),fun _ h => N.restriction_null (section_null hD) h⟩

end Curvature.Optical.AngularGeometry
