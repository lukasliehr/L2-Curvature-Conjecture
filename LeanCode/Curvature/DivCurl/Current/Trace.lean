import Curvature.DivCurl.Current.Field

/-!
# The two terms in the divergence of the current

Part 20, Corollary 135.9 (`lem:divcurl:spacetime`).
Evaluate both terms in the same frame at the same point. The first
derivative of each tensor occupies its first lower slot. The two
derivative directions of the second form retain their order.
-/

open Filter Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Curvature.DivCurl

open Tensor

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "I" => 𝓘(ℝ, E)

/-- The divergence of a smooth vector tensor, with the pointwise basis
chosen independently of the model-space basis used in the derivatives. -/
theorem divergence_component_sum {g : BilinearField I M} (hg : SmoothMetric I g)
    {A : Field E M 1 0} (hA : RegularOn (finBasis ℝ E) ∞ A univ) (p : M)
    (b : Basis Spatial ℝ (TangentSpace I p)) :
    hg.divergence (vectorFieldEquiv E M A) p =
      ∑ i, components b 1 0 (covAt (finBasis ℝ E) hg A p (b i)) (![i], Fin.elim0) := by
  rw [← contract_covariantDerivative_eq_divergence (finBasis ℝ E) hg isOpen_univ
    (mem_univ p) hA, ← scalar_component b _ Fin.elim0 Fin.elim0, Tensor.contract_components]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : Fin.cons i (Fin.elim0 : Fin 0 → Spatial) = ![i] := by
    funext j
    fin_cases j
    rfl
  have he := insert_basis b (covariantDerivative (finBasis ℝ E) hg A p) i ![i] Fin.elim0
  rw [covariantDerivative_insert, hi] at he
  rw [Fin.insertNth_zero', hi]
  exact he.symm

namespace MaximalVacuum

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
    [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}

theorem derivative_current_component (b : Frame h.spatial p) (i : Spatial) :
    components b.val 1 0
      (pointCurrent (h.spatial.flat p)
        (covAt (finBasis ℝ E) h.spatial.toSmoothMetric h.kTensor p (b.val i)) (h.dkTensor p) +
       pointCurrent (h.spatial.flat p) (h.kTensor p)
        (covAt (finBasis ℝ E) h.spatial.toSmoothMetric h.dkTensor p (b.val i)))
      (![i], Fin.elim0) =
    ∑ j, ∑ l, (h.dkArray b i j l * h.dkArray b j i l + h.kBlock b j l * h.ddkArray b i j i l) := by
  have he := pointCurrent_components (h.spatial.flat p) (h.spatial.symm p)
    b.val (fun a l ↦ b.property a l)
  rw [map_add, Pi.add_apply, he, he]
  simp only [h.covAt_kBlock, h.covAt_dkArray, Finset.sum_add_distrib]
  rfl

end MaximalVacuum
end Curvature.DivCurl
