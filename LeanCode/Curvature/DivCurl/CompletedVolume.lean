import Curvature.Geometry.SpatialNorms
import Curvature.Measure.GeometryBackground

/-!
# Borel volume and completed spatial volume

Lemma 135.2, `st:fb206-1:completed-volume`, part20.tex lines 2421–2454.
The two domains of integration have different measurable structures, and
the identity map from the completion preserves the underlying measure.
-/

open MeasureTheory Module Set
open scoped ENNReal Manifold ContDiff

namespace Curvature.IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)
    (b : OrthonormalBasis ι ℝ E)

theorem spatialVolume_preserving :
    MeasurePreserving (α := hg.spatialSpace b) (β := M) id
      (hg.spatialVolume b) (hg.volumeMeasure b) :=
  measurePreserving_from_completion (hg.volumeMeasure b)

theorem spatialVolume_measurable {Y : Type*} [MeasurableSpace Y]
    {f : M → Y} (hf : Measurable f) : Measurable (α := hg.spatialSpace b) f :=
  hf.comp (hg.spatialVolume_preserving b).measurable

theorem lintegral_spatialVolume {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂hg.spatialVolume b) = ∫⁻ x, f x ∂hg.volumeMeasure b :=
  (hg.spatialVolume_preserving b).lintegral_comp hf

theorem integrable_spatialVolume_iff {f : M → ℝ} :
    Integrable (α := hg.spatialSpace b) f (hg.spatialVolume b) ↔
      Integrable f (hg.volumeMeasure b) :=
  integrable_completion_iff

theorem integral_spatialVolume (f : M → ℝ) :
    (∫ x, f x ∂hg.spatialVolume b) = ∫ x, f x ∂hg.volumeMeasure b :=
  integral_completion_eq

/-- All conclusions of Lemma 135.2. The real integral equality and the
equivalence of integrability also hold for arbitrary representatives. -/
theorem completed_volume :
    (∀ A : Set M, hg.spatialVolume b A = hg.volumeMeasure b A) ∧
    (∀ f : M → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂hg.spatialVolume b) = ∫⁻ x, f x ∂hg.volumeMeasure b) ∧
    ∀ f : M → ℝ, (Integrable (α := hg.spatialSpace b) f (hg.spatialVolume b) ↔
      Integrable f (hg.volumeMeasure b)) ∧
      (∫ x, f x ∂hg.spatialVolume b) = ∫ x, f x ∂hg.volumeMeasure b :=
  ⟨hg.spatialVolume_apply b, fun _ => hg.lintegral_spatialVolume b,
    fun f => ⟨hg.integrable_spatialVolume_iff b, hg.integral_spatialVolume b f⟩⟩

end Curvature.IsRiemannian
