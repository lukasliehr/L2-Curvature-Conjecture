import Curvature.Measure.GeometryBackground
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Completed integration and Euclidean volume for normalized data

Part 8, Lemma 46.1 (`st:xb-059:completion-integrals`) and Remark 46.4
(`st:fd059-1:background`). The identities in Lemma 46.1 hold for an
arbitrary original measure, independently of local finiteness.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace Curvature

theorem lintegral_completion_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ.completion) = ∫⁻ x, f x ∂μ :=
  (measurePreserving_from_completion μ).lintegral_comp hf

/-- Both integral identities, with the integrability equivalence in the
real case. The real identity also holds for nonintegrable inputs under
the convention for the Bochner integral in mathlib. -/
theorem completion_integrals {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {h : X → ℝ≥0∞} (hh : Measurable h) (u : X → ℝ) :
    (∫⁻ x, h x ∂μ.completion) = (∫⁻ x, h x ∂μ) ∧
    (Integrable u μ ↔ Integrable (α := NullMeasurableSpace X μ) u μ.completion) ∧
    (∫ x, u x ∂μ.completion) = ∫ x, u x ∂μ :=
  ⟨lintegral_completion_eq hh, integrable_completion_iff.symm, integral_completion_eq⟩

namespace NormalizedData

local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem compactness :
    (∀ x : V, ∀ R : ℝ, IsCompact (closedBall x R)) ∧
    (∀ K : Set V, IsCompact K → ∀ f : V → ℝ, ContinuousOn f K → BddAbove (f '' K)) :=
  ⟨isCompact_closedBall, fun _ hK _ hf ↦ hK.bddAbove_image hf⟩

theorem volume_properties :
    (volume : Measure V).IsAddHaarMeasure ∧
    (∀ K : Set V, IsCompact K → volume K < ⊤) ∧
    (∀ U : Set V, IsOpen U → U.Nonempty → 0 < volume U) ∧
    (∀ K : Set V, IsCompact K → ∀ f : V → ℝ, ContinuousOn f K → IntegrableOn f K) ∧
    (∀ f : V → ℝ, Continuous f → HasCompactSupport f → Integrable f) :=
  ⟨inferInstance, fun _ hK ↦ hK.measure_lt_top, fun _ hU h ↦ hU.measure_pos volume h,
    fun _ hK _ hf ↦ hf.integrableOn_compact hK,
    fun _ hf hs ↦ hf.integrable_of_hasCompactSupport hs⟩

theorem null_filter :
    ae (volume : Measure V).completion = ae (volume : Measure V) :=
  Measure.ae_completion _

theorem continuous_eq_of_ae_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : V → Y} (hf : Continuous f) (hg : Continuous g) :
    (f =ᵐ[volume] g ↔ f = g) ∧ (f =ᵐ[(volume : Measure V).completion] g ↔ f = g) := by
  have he : f =ᵐ[volume] g ↔ f = g :=
    ⟨fun h ↦ Measure.eq_of_ae_eq h hf hg, fun h ↦ h ▸ EventuallyEq.rfl⟩
  exact ⟨he, he⟩

end NormalizedData
end Curvature
