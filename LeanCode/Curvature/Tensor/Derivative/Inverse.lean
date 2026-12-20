import Curvature.Tensor.Derivative.Metric

/-!
# Parallelism of the inverse metric

Lower the two slots to recover the original symmetric form. Since lowering
commutes with covariant differentiation, the derivative of the inverse
vanishes, with no positivity assumption on the form.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Tensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lower_inverseTensor {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (hs : ∀ u v, L u v = L v u) :
    lower L (0 : Fin 1) (0 : Fin 2)
      (lower L (0 : Fin 2) (0 : Fin 1) (inverseTensor b L)) = ofBilinear L.toLinearMap := by
  apply (components b 0 2).injective
  funext ij
  obtain ⟨I, J⟩ := ij
  rw [components_eq_evaluate, components_eq_evaluate, ofBilinear_apply]
  simp only [inverseTensor, map_sum, lower_elementary, evaluate_elementary, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul, Fin.prod_univ_two, Fin.insertNth_zero', Fin.cons_zero,
    Function.comp_apply, Fin.zero_succAbove, Matrix.cons_val_zero,
    LinearEquiv.apply_symm_apply]
  change (∑ i, L (b i) (b (J 0)) * b.dualBasis i (b (J 1))) = L (b (J 0)) (b (J 1))
  rw [← evaluation_sum b (L (b (J 0))) (b (J 1))]
  exact Finset.sum_congr rfl fun _ _ => by rw [hs]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {p : M} {g : BilinearField 𝓘(ℝ, E) M} {r s : ℕ}

local notation "I₀" => 𝓘(ℝ, E)

theorem lower_inverseField (hg : SmoothMetric I₀ g) :
    hg.lowerSlot (0 : Fin 1) (0 : Fin 2)
      (hg.lowerSlot (0 : Fin 2) (0 : Fin 1) hg.inverseTensorField) = ofFormField g := by
  funext p
  letI := tangent_finite I₀ p
  exact lower_inverseTensor (preferred (finBasis ℝ E) p) (hg.flat p) (hg.symm p)

theorem covAlong_inverse (hg : SmoothMetric I₀ g) (b : Basis ι ℝ E) (p : M)
    (X : TangentField E M) : covAlong b hg X hg.inverseTensorField p = 0 := by
  have h := hg.smooth_inverseTensorField b
  have h' := hg.smooth_lowerSlot b (0 : Fin 2) (0 : Fin 1) h
  have he := covAlong_lowerSlot hg X isOpen_univ (mem_univ p) h' (0 : Fin 1) (0 : Fin 2)
  rw [lower_inverseField, covAlong_lowerSlot hg X isOpen_univ (mem_univ p) h] at he
  apply (lower (hg.flat p) (0 : Fin 2) (0 : Fin 1)).injective
  apply (lower (hg.flat p) (0 : Fin 1) (0 : Fin 2)).injective
  rw [← he, map_zero, map_zero, covAlong, covAt_metric]

theorem covariantDerivative_inverse (hg : SmoothMetric I₀ g) (b : Basis ι ℝ E) :
    covariantDerivative b hg hg.inverseTensorField = 0 := by
  classical
  funext p
  apply ext_insert (preferred b p)
  intro v
  rw [covariantDerivative_insert, Pi.zero_apply, map_zero]
  have h := covAlong_inverse hg b p (Pi.single p v)
  simpa only [covAlong, Pi.single_eq_same] using h

end Curvature.Tensor
