import Curvature.Measure.ChartDensity
import Curvature.Measure.Diffeomorphism

/-!
# Chart substitutions and the area of an induced metric

Item (7) of `st:bel:cutoff-background`. On arbitrary measurable sets
use the given within derivative. On an open chart the ambient
derivative works on each measurable subset, even a null subset.
The Gram matrix in the induced measure is evaluated on the pushed
coordinate vectors.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal Manifold
noncomputable section

namespace Curvature.Bel.Cutoff

section Jacobian

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E}

theorem substitution {F : E → E} {D : E → E →L[ℝ] E} (hs : MeasurableSet s)
    (hi : InjOn F s) (hd : ∀ x ∈ s, HasFDerivWithinAt F (D x) s x)
    (g : E → ℝ≥0∞) (u : E → V) :
    (∫⁻ y in F '' s, g y ∂μ) = (∫⁻ x in s, ENNReal.ofReal |(D x).det| * g (F x) ∂μ) ∧
    (IntegrableOn u (F '' s) μ ↔ IntegrableOn (fun x => |(D x).det| • u (F x)) s μ) ∧
    (∫ y in F '' s, u y ∂μ) = ∫ x in s, |(D x).det| • u (F x) ∂μ :=
  (Wave.jacobian_substitution μ hs hi hd g u).2

variable {e : OpenPartialHomeomorph E E}

theorem chart_substitution (he : ContDiffOn ℝ 1 e e.source)
    (hs : MeasurableSet s) (h : s ⊆ e.source) (g : E → ℝ≥0∞) (u : E → V) :
    let D := fderiv ℝ e
    (∫⁻ y in e '' s, g y ∂μ) = (∫⁻ x in s, ENNReal.ofReal |(D x).det| * g (e x) ∂μ) ∧
    (IntegrableOn u (e '' s) μ ↔ IntegrableOn (fun x => |(D x).det| • u (e x)) s μ) ∧
    (∫ y in e '' s, u y ∂μ) = ∫ x in s, |(D x).det| • u (e x) ∂μ :=
  substitution μ hs (e.injOn.mono h) (Wave.patch_derivative e.open_source he h) g u

/-- This includes the Borel structures on all finite-dimensional real
or complex targets. Equality classes refer to the restricted measures. -/
theorem chart_versions {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] (he : ContDiffOn ℝ 1 e.symm e.target)
    {f g : E → Y} (hf : NullMeasurable f (μ.restrict e.target))
    (hfg : f =ᵐ[μ.restrict e.target] g) :
    NullMeasurable (f ∘ e) (μ.restrict e.source) ∧
      f ∘ e =ᵐ[μ.restrict e.source] g ∘ e :=
  ⟨(chart_pullback_measurable he hf).nullMeasurable,chart_pullback_ae he hfg⟩

theorem chart_completed (he : ContDiffOn ℝ 1 e e.source)
    (hi : ContDiffOn ℝ 1 e.symm e.target) {g : E → ℝ≥0∞}
    (hg : NullMeasurable g (μ.restrict e.target)) :
    (∀ N : Set E, (μ.restrict e.target).completion N = 0 →
      (μ.restrict e.source).completion (e ⁻¹' N) = 0) ∧
    (∫⁻ y, g y ∂(μ.restrict e.target).completion) =
      ∫⁻ x, g (e x) * ENNReal.ofReal |(fderiv ℝ e x).det| ∂(μ.restrict e.source).completion :=
  ⟨fun _ h => chart_preimage_null (μ := μ) hi h,(completed_substitution he hi hg).2.2⟩

end Jacobian

theorem induced_volume {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K M N : Type*} [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {j : M → N} {g : BilinearField J N} (X : MetricCoordinates I M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (hg : SmoothMetric I (inducedField I J j g))
    (hp : ∀ p u, u ≠ 0 → 0 < inducedField I J j g p u u)
    {f : M → ℝ≥0∞} (hf : Measurable f) (hs : Function.support f ⊆ X.target) :
    (∫⁻ p, f p ∂hg.volumeMeasure b) =
      ∫⁻ y in X.source, f (X.toFun y) * ENNReal.ofReal
        (Real.sqrt (Matrix.of fun i k => g (j (X.toFun y))
          (mfderiv I J j (X.toFun y) (X.paramD y (b i)))
          (mfderiv I J j (X.toFun y) (X.paramD y (b k)))).det) := by
  rw [hg.lintegral_volumeMeasure b X hf hs]
  apply setLIntegral_congr_fun X.source_measurable
  intro y hy
  dsimp only
  rw [induced_density X b hg hp hy]

end Curvature.Bel.Cutoff
