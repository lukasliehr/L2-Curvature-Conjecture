import Curvature.Measure.Divergence
import Curvature.Harmonic.Chart

/-!
# Integral of a compactly supported divergence

Lemma `st:fm006-2:compact-divergence`. In global integration by
parts use the constant test one. Its support intersects the field's
support in a compact set even when the manifold has infinite volume.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature

theorem SmoothMetric.compact_divergence {E M ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [Fintype ι] [DecidableEq ι] {g : BilinearField 𝓘(ℝ,E) M}
    (hg : SmoothMetric 𝓘(ℝ,E) g) (b : OrthonormalBasis ι ℝ E)
    {Z : ∀ p : M, TangentSpace 𝓘(ℝ,E) p}
    (hZ : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent 1 (T% Z)) (hK : IsCompact (vectorSupport Z)) :
    Integrable (hg.divergence Z) (hg.volumeMeasure b) ∧
      (∫ p, hg.divergence Z p ∂hg.volumeMeasure b) = 0 := by
  have hc : IsCompact (tsupport (fun _ : M => (1:ℝ)) ∩ vectorSupport Z) :=
    hK.inter_left (isClosed_tsupport _)
  obtain ⟨hi,_,he⟩ := hg.global_parts b hZ contMDiff_const hc
  simpa only [one_mul,mvfderiv_const,zero_apply,integral_zero,neg_zero] using And.intro hi he

open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)

theorem IsRiemannian.compact_divergence {M : Type*}
    [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {Z : ∀ p : M, TangentSpace I p}
    (hZ : ContMDiff I (I).tangent ∞ (T% Z)) (hK : IsCompact (vectorSupport Z)) :
    Integrable (hg.divergence Z) (volumeMeasure hg) ∧
      (∫ p, hg.divergence Z p ∂volumeMeasure hg) = 0 :=
  hg.toSmoothMetric.compact_divergence (EuclideanSpace.basisFun (Fin 3) ℝ)
    (hZ.of_le (by simp)) hK

end Curvature
