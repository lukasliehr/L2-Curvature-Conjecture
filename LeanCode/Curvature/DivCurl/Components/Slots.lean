import Curvature.DivCurl.Components.Current

/-!
# Contracting the commutator on the two slots of the second form

For `lem:divcurl:spacetime`, the curvature acts on each lower slot
with a negative sign. Here the two action sums are evaluated on a
fixed orthonormal basis of the spatial tangent space.
-/

noncomputable section

open Module Filter Set
open scoped Topology Manifold ContDiff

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

local notation "I" => 𝓘(ℝ, E)

theorem ddk_insert (b : Frame h.spatial p) (i j k l : Spatial) :
    Tensor.components b.val 0 2 (Tensor.insert 0 (b.val j) (Tensor.insert 0 (b.val i)
      (Tensor.covariantDerivative (finBasis ℝ E) h.spatial.toSmoothMetric h.dkTensor p)))
        (Fin.elim0, ![k,l]) = h.ddkArray b i j k l := by
  rw [Tensor.insert_basis, Tensor.insert_basis, h.ddkArray_components]
  have he : (Fin.cons i (Fin.cons j ![k,l]) : Fin 4 → Spatial) = ![i,j,k,l] := by
    funext a
    fin_cases a <;> rfl
  rw [he]

theorem mixed_coord (b : Frame h.spatial p) (i j a k : Spatial) :
    b.val.dualBasis a (h.spatial.mixed p (b.val i) (b.val j) (b.val k)) =
      curvature h.spatial b i j a k := by
  rw [Basis.dualBasis_apply, ← b.property.coord, curvature_apply]
  rfl

theorem k_component (b : Frame h.spatial p) (L : Fin 2 → Spatial) :
    Tensor.components b.val 0 2 (h.kTensor p) (Fin.elim0, L) = h.kBlock b (L 0) (L 1) := by
  letI := tangent_finite I p
  rw [h.kBlock_apply, kTensor, Tensor.ofFormField, Tensor.components_eq_evaluate,
    Tensor.ofBilinear_apply]
  rfl

theorem commutator_slots (b : Frame h.spatial p) (i j k l : Spatial) :
    (0 : ℝ) - (∑ m : Fin 2, ∑ a : Spatial,
      b.val.dualBasis a (h.spatial.mixed p (b.val i) (b.val j) (b.val (![k,l] m))) *
      Tensor.components b.val 0 2 (h.kTensor p)
        (Fin.elim0, Function.update ![k,l] m a)) =
      -(∑ a, curvature h.spatial b i j a k * h.kBlock b a l) -
        ∑ a, curvature h.spatial b i j a l * h.kBlock b k a := by
  simp only [Fin.sum_univ_two, h.k_component, h.mixed_coord, Function.update_self,
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, neg_add, sub_eq_add_neg]

end Curvature.DivCurl.MaximalVacuum
