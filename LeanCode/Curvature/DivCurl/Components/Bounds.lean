import Curvature.DivCurl.Components.Constraint
import Curvature.DivCurl.Components.Commute
import Curvature.DivCurl.Current

/-!
# Pointwise divergence bound for the maximal hypersurface current

Combine the commutator, the differentiated trace and the full product
rule evaluated at a single point for `lem:divcurl:spacetime`.
-/

open Module Filter Set
open scoped Topology Manifold ContDiff

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}


/-- The lower bound for the divergence of the constructed smooth current
on the original manifold, including an embedding into an ambient face. -/
theorem current_divergence_le (p : M) :
    h.dkLength p ^ 2 + 1 / 2 * h.kLength p ^ 4 ≤
      h.spatial.divergence h.currentVector p + 5 / 8 * h.ambientLength p ^ 2 := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim p
  exact h.current_divergence_of_trace b (fun i j l ↦ h.ddk_commute b i j i l) _
    (h.currentVector_divergence (h.k_smooth _) b)

end Curvature.DivCurl.MaximalVacuum
