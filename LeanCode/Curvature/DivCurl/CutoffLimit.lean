import Curvature.DivCurl.CompletedVolume
import Curvature.DivCurl.Exhaustion
import Curvature.DivCurl.Limit

/-!
# Global bounds from a geometric cutoff sequence

Corollary 135.9, `lem:divcurl:spacetime`. The real compact estimates and
the global extended norms all use the same completed metric volume.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Manifold ContDiff Topology

namespace Curvature.DivCurl

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)
    (b : OrthonormalBasis ι ℝ E) (c : hg.CutoffSequence) {K G R Ric : M → ℝ}

include c in
theorem cutoff_estimate (hK : Continuous K) (hG : Continuous G) (hR : Continuous R)
    (hK₂ : hg.scalarLp b 2 univ K < ⊤)
    (hRic : ∀ x, |Ric x| ≤ |R x| / 2 + K x ^ 2)
    (hc : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 ψ → HasCompactSupport ψ →
      CompactEstimate (X := hg.spatialSpace b) (hg.spatialVolume b) K G R ψ
        (hg.differentialNorm ψ)) :
    hg.scalarLp b 2 univ G + hg.scalarLp b 4 univ K ^ 2 + hg.scalarLp b 2 univ Ric ≤
      4 * hg.scalarLp b 2 univ R ∧
      4 * hg.scalarLp b 2 univ R ≤ 11 * hg.scalarLp b 2 univ R := by
  simp only [hg.scalarLp_univ] at hK₂ ⊢
  have hm : MemLp (α := hg.spatialSpace b) K 2 (hg.spatialVolume b) :=
    ⟨(hg.spatialVolume_measurable b hK.measurable).aestronglyMeasurable, hK₂⟩
  exact global_estimate (X := hg.spatialSpace b) (χ := c.χ)
    (dχ := fun m => hg.differentialNorm (c.χ m)) hm
    (hg.spatialVolume_measurable b hG.measurable) (hg.spatialVolume_measurable b hR.measurable)
    hRic (fun m => hg.spatialVolume_measurable b (c.regular m).continuous.measurable)
    (fun m => hg.spatialVolume_measurable b
      (hg.continuous_differentialNorm (c.regular m)).measurable)
    c.bounds c.limit c.abs_differential_le c.tendsto_ε
    (fun m => hc (c.χ m) (c.regular m) (c.compact m))

end Curvature.DivCurl
