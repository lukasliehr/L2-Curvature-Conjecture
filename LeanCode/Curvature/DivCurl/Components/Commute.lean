import Curvature.DivCurl.Components.Slots
import Curvature.DivCurl.Vacuum.Regular
import Curvature.Tensor.Commutation

/-!
# The two curvature actions in the constrained second derivative

For `lem:divcurl:spacetime`, specialize covariant commutation to the
actual second form. Its two covariant slots contribute separately with
a minus sign. The calculation does not diagonalize the second form.
-/

open Module Filter Set
open scoped Topology Manifold ContDiff

noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}


/-- Full second derivative commutator on the two original covariant slots. -/
theorem ddk_commute (b : Frame h.spatial p) (i j k l : Spatial) :
    h.ddkArray b i j k l - h.ddkArray b j i k l =
      -(∑ a, curvature h.spatial b i j a k * h.kBlock b a l) -
        ∑ a, curvature h.spatial b i j a l * h.kBlock b k a := by
  have hk : Tensor.RegularOn (finBasis ℝ E) ∞ h.kTensor univ := h.k_smooth _
  have he := Tensor.covariant_commutation h.spatial.toSmoothMetric isOpen_univ
    (mem_univ p) hk b.val (b.val i) (b.val j) Fin.elim0 ![k,l]
  rw [← h.ddk_insert b i j k l, ← h.ddk_insert b j i k l]
  refine he.trans ?_
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  exact h.commutator_slots b i j k l

end Curvature.DivCurl.MaximalVacuum
