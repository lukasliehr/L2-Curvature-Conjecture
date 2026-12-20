import Curvature.DivCurl.Assembly.Current
import Curvature.DivCurl.Components.Bounds

/-!
# Maximal hypersurfaces in vacuum

Corollary 135.9, `lem:divcurl:spacetime` (part20.tex, lines 2729–2855).
All norms are for the completed volume of the induced Riemannian metric.
The global estimate makes no finiteness assumption on curvature or the
covariant derivative of the second form. Compact weights may be signed.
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
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)
    [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)

local notation "I" => 𝓘(ℝ, E)

/-- The compact bounds alone need neither a global L² hypothesis nor an exhaustion. -/
theorem compact_spacetime {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ)
    (hc : HasCompactSupport ψ) :
    CompactEstimate (X := h.spatial.spatialSpace b) (h.spatial.spatialVolume b)
      h.kLength h.dkLength h.ambientLength ψ (h.spatial.differentialNorm ψ) := by
  exact compact_estimate_of_current h.spatial b h.continuous_kLength h.continuous_dkLength
    h.continuous_ambientLength h.currentVector_C1 h.currentVector_norm_le
    h.current_divergence_le hψ hc

/-- The global estimate, together with all compact L² memberships and bounds. -/
theorem spacetime (hK : h.kMemL2 b) (hc : Nonempty h.spatial.CutoffSequence) :
    h.SpacetimeEstimate b := by
  obtain ⟨c⟩ := hc
  exact h.spacetime_of_current b c hK h.current_divergence_le

/-- **Corollary 135.9**, including finiteness before passage from the four
weighted extended norms to their real values. -/
theorem divcurl_spacetime (hK : h.kMemL2 b) (hc : Nonempty h.spatial.CutoffSequence) :
    h.spatial.tensorLp b 2 univ h.dkTensor + h.spatial.tensorLp b 4 univ h.kTensor ^ 2 +
      h.spatial.tensorLp b 2 univ h.ricciTensor ≤ 4 * h.spatial.scalarLp b 2 univ h.ambientLength ∧
    4 * h.spatial.scalarLp b 2 univ h.ambientLength ≤
      11 * h.spatial.scalarLp b 2 univ h.ambientLength ∧
    ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 ψ → HasCompactSupport ψ →
      let B := h.spatial.scalarLp b 2 univ (fun x => ψ x * h.ambientLength x)
      let D := h.spatial.scalarLp b 2 univ
        (fun x => h.spatial.differentialNorm ψ x * h.kLength x)
      let X := h.spatial.tensorLp b 2 univ (fun x => ψ x • h.dkTensor x)
      let Y := h.spatial.scalarLp b 2 univ (fun x => ψ x * h.kLength x ^ 2)
      let A := D.toReal ^ 2 + 5 / 8 * B.toReal ^ 2
      B < ⊤ ∧ D < ⊤ ∧ X < ⊤ ∧ Y < ⊤ ∧
        X.toReal ≤ Real.sqrt A + D.toReal ∧ Y.toReal ≤ Real.sqrt (2 * A) := by
  have he := h.spacetime b hK hc
  exact ⟨he.global_bound, he.relaxed, fun _ => he.weighted⟩

end Curvature.DivCurl.MaximalVacuum
