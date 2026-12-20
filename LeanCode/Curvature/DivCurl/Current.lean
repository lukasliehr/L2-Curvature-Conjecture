import Curvature.DivCurl.Current.Derivative
import Curvature.DivCurl.Current.Trace

/-!
# Divergence of the div–curl current in a spatial frame

Part 20, Corollary 135.9 (`lem:divcurl:spacetime`). The global vector is
the vector represented by the same tensor that occurs in both terms of
the product rule. No frame is differentiated.
-/

open Filter Module Set
open scoped Manifold ContDiff

namespace Curvature.DivCurl.MaximalVacuum

open Tensor

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}

/-- The exact positive product term and ordered second derivative term,
before commuting any derivative slots. -/
theorem currentVector_divergence (hk : RegularOn (finBasis ℝ E) ∞ h.kTensor univ)
    (b : Frame h.spatial p) :
    h.spatial.divergence h.currentVector p =
      ∑ i, ∑ j, ∑ l, (h.dkArray b i j l * h.dkArray b j i l +
        h.kBlock b j l * h.ddkArray b i j i l) := by
  have hd : RegularOn (finBasis ℝ E) ∞ h.dkTensor univ :=
    smooth_covariantDerivative h.spatial.toSmoothMetric isOpen_univ hk
  unfold currentVector
  rw [divergence_component_sum h.spatial.toSmoothMetric (h.currentTensor_regular hk) p b.val]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold currentTensor
  rw [covAt_current h.spatial.toSmoothMetric isOpen_univ (mem_univ p) hk hd]
  exact h.derivative_current_component b i

end Curvature.DivCurl.MaximalVacuum
