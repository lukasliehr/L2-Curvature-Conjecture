import Curvature.DivCurl.Assembly.Estimate

/-!
# Weighted bounds in the geometric norms

For Corollary 135.9, `lem:divcurl:spacetime`, convert both sides of the
compact estimates back to the original norms. In particular the left side
with one derivative is the length of the scaled tensor in its fibre.
-/

open Filter Module MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {h : MaximalVacuum (E := E) g j T o}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : OrthonormalBasis ι ℝ E}

theorem SpacetimeEstimate.weighted (he : h.SpacetimeEstimate b)
    {ψ : M → ℝ} (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 ψ) (hc : HasCompactSupport ψ) :
    let B := h.spatial.scalarLp b 2 univ (fun x => ψ x * h.ambientLength x)
    let D := h.spatial.scalarLp b 2 univ
      (fun x => h.spatial.differentialNorm ψ x * h.kLength x)
    let X := h.spatial.tensorLp b 2 univ (fun x => ψ x • h.dkTensor x)
    let Y := h.spatial.scalarLp b 2 univ (fun x => ψ x * h.kLength x ^ 2)
    let A := D.toReal ^ 2 + 5 / 8 * B.toReal ^ 2
    B < ⊤ ∧ D < ⊤ ∧ X < ⊤ ∧ Y < ⊤ ∧
      X.toReal ≤ Real.sqrt A + D.toReal ∧ Y.toReal ≤ Real.sqrt (2 * A) := by
  have he' := he.compact ψ hψ hc
  dsimp only
  rw [h.tensorLp_weight b, IsRiemannian.scalarLp_univ, IsRiemannian.scalarLp_univ,
    IsRiemannian.scalarLp_univ]
  refine ⟨he'.curvature.2, he'.error.2, he'.gradient.2, he'.square.2, ?_⟩
  have hb := he'.bounds
  dsimp only at hb
  rw [← toReal_eLpNorm he'.curvature.1, ← toReal_eLpNorm he'.error.1,
    ← toReal_eLpNorm he'.gradient.1, ← toReal_eLpNorm he'.square.1] at hb
  exact hb

end Curvature.DivCurl.MaximalVacuum
