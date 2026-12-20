import Curvature.DivCurl.Components.Constraint
import Curvature.DivCurl.Assembly.Weighted

/-!
# The current of the actual second form

Corollary 135.9, `lem:divcurl:spacetime`. Smoothness and the length bound
are properties of the current constructed by raising and contracting the
slots of the second form and its first covariant derivative.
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

local notation "I" => 𝓘(ℝ, E)

theorem currentVector_C1 : ContMDiff I (I).tangent 1 (T% h.currentVector) := by
  have hc : ContMDiff I (I).tangent ∞ (T% h.currentVector) :=
    contMDiffOn_univ.mp (h.currentVector_smooth (h.k_smooth _))
  exact hc.of_le (by simp)

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)

theorem spacetime_of_current (c : h.spatial.CutoffSequence) (hK : h.kMemL2 b)
    (hdiv : ∀ p, h.dkLength p ^ 2 + 1 / 2 * h.kLength p ^ 4 ≤
      h.spatial.divergence h.currentVector p + 5 / 8 * h.ambientLength p ^ 2) :
    h.SpacetimeEstimate b := by
  refine h.spacetime_of_bounds b c hK h.currentVector_C1 h.currentVector_norm_le hdiv ?_
  intro p
  obtain ⟨e⟩ := frame_nonempty h.spatial h.spatial_dim p
  exact h.ricciLength_bound e (h.components e).1

end Curvature.DivCurl.MaximalVacuum
