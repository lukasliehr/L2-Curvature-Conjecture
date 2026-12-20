import Curvature.Geometry.GeometricCurvature
import Mathlib.Tactic.FinCases

/-!
# Curvature in the mixed and covariant tensor bundles

The fully covariant order is `(X,Y,Z,W)` with value `g(R(X,Y)W,Z)`.
For the mixed tensor the lower order is `(W,X,Y)`, with the acted-on
vector first. Pair symmetry allows raising the first slot to obtain
the latter order without an implicit permutation.
-/

open Filter Module Set IsManifold Bundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart Atlas

namespace Tensor

theorem raise_first_four_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
    (T : Tensor V 0 4) (α : Fin 1 → Dual ℝ V) (w : Fin 3 → V) :
    evaluate α w ((lower L (0 : Fin 1) (0 : Fin 4)).symm T) =
      evaluate Fin.elim0 ![L.symm (α 0), w 0, w 1, w 2] T := by
  induction T using induction (finBasis ℝ V) with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha => simp only [map_smul, ha]
  | elem v a =>
    have H : α 0 (L.symm (a 0)) = a 0 (L.symm (α 0)) := by
      simpa only [LinearEquiv.apply_symm_apply] using hs (L.symm (α 0)) (L.symm (a 0))
    rw [raise_elementary, evaluate_elementary, evaluate_elementary]
    simp only [Fin.prod_univ_one, Fin.prod_univ_three, Fin.prod_univ_four,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.insertNth_apply_same,
      Function.comp_apply, Fin.zero_succAbove, H]
    change a 0 (L.symm (α 0)) * (a 1 (w 0) * a 2 (w 1) * a 3 (w 2)) =
      a 0 (L.symm (α 0)) * a 1 (w 0) * a 2 (w 1) * a 3 (w 2)
    ring

end Tensor

namespace SmoothMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "I" => 𝓘(ℝ, E)

/-- The all-covariant curvature as an actual tensor product field. -/
def curvatureTensor (hg : SmoothMetric I g) : Tensor.Field E M 0 4 := fun p =>
  letI := tangent_finite I p
  (Tensor.covariantEquiv (TangentSpace I p) 4).symm (hg.jet 0 p).toMultilinearMap

theorem curvatureTensor_apply (hg : SmoothMetric I g)
    (α : Fin 0 → Dual ℝ (TangentSpace I p)) (v : Fin 4 → TangentSpace I p) :
    Tensor.evaluate α v (hg.curvatureTensor p) = hg.four p (v 0) (v 1) (v 2) (v 3) := by
  letI := tangent_finite I p
  rw [← Tensor.covariant_apply, curvatureTensor, LinearEquiv.apply_symm_apply]
  have h : ![v 0, v 1, v 2, v 3] = v := by funext i; fin_cases i <;> rfl
  rw [four, h]
  rfl

theorem curvatureTensor_inChart (hg : SmoothMetric I g) (b : Basis ι ℝ E)
    (hχ : χ ∈ maximalAtlas I ∞ M) (P : Fin 0 → ι) (Q : Fin 4 → ι) {x : E} (hx : x ∈ χ.target) :
    Tensor.inChart b χ hg.curvatureTensor P Q x = curvature (coefficients χ g) x (b ∘ Q) := by
  obtain ⟨z, hz, rfl⟩ := χ.surjOn hx
  rw [Tensor.inChart_apply b hχ hz, Tensor.components_eq_evaluate, curvatureTensor_apply,
    hg.four_inChart hχ hz]
  simp only [Function.comp_apply, coordinateBasis_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Smoothness in every compatible chart. -/
theorem smooth_curvatureTensor (hg : SmoothMetric I g) (b : Basis ι ℝ E) :
    Tensor.RegularOn b ∞ hg.curvatureTensor univ := by
  letI := FiniteDimensional.complete ℝ E
  intro χ hχ P Q
  rw [preimage_univ, inter_univ]
  let L : (E [×4]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => E) ℝ (b ∘ Q)
  exact (L.contDiff.comp_contDiffOn (hg.chart_metric hχ).smooth_curvature).congr
    fun _ hx => hg.curvatureTensor_inChart b hχ P Q hx

/-- In the order `(Z,W,X,Y)` the lowered curvature has the same values as
the original tensor by pair symmetry. -/
theorem curvatureTensor_rotated (hg : SmoothMetric I g) (z w x y : TangentSpace I p) :
    Tensor.evaluate Fin.elim0 ![z,w,x,y] (hg.curvatureTensor p) =
      g p (hg.mixed p x y w) z := by
  rw [hg.curvatureTensor_apply]
  exact (hg.pair_symmetry z w x y).trans (hg.lower_mixed x y z w)

/-- The first index is raised with the actual geometric metric. -/
def mixedTensor (hg : SmoothMetric I g) : Tensor.Field E M 1 3 :=
  (hg.lowerSlot (0 : Fin 1) (0 : Fin 4)).symm hg.curvatureTensor

theorem mixedTensor_apply (hg : SmoothMetric I g)
    (α : Fin 1 → Dual ℝ (TangentSpace I p)) (v : Fin 3 → TangentSpace I p) :
    Tensor.evaluate α v (hg.mixedTensor p) = α 0 (hg.mixed p (v 1) (v 2) (v 0)) := by
  letI := tangent_finite I p
  change Tensor.evaluate α v ((Tensor.lower (hg.flat p) (0 : Fin 1) (0 : Fin 4)).symm
    (hg.curvatureTensor p)) = _
  rw [Tensor.raise_first_four_apply _ (hg.symm p), hg.curvatureTensor_rotated,
    hg.symm p, hg.sharp_apply]

theorem smooth_mixedTensor (hg : SmoothMetric I g) (b : Basis ι ℝ E) :
    Tensor.RegularOn b ∞ hg.mixedTensor univ :=
  hg.smooth_raiseSlot b (0 : Fin 1) (0 : Fin 4) (hg.smooth_curvatureTensor b)

theorem mixedTensor_inChart (hg : SmoothMetric I g) (b : Basis ι ℝ E)
    (hχ : χ ∈ maximalAtlas I ∞ M) (P : Fin 1 → ι) (Q : Fin 3 → ι) {x : E} (hx : x ∈ χ.target) :
    Tensor.inChart b χ hg.mixedTensor P Q x =
      b.dualBasis (P 0) (curvatureOp (christoffel (coefficients χ g)) x
        (b (Q 1)) (b (Q 2)) (b (Q 0))) := by
  obtain ⟨z, hz, rfl⟩ := χ.surjOn hx
  rw [Tensor.inChart_apply b hχ hz, Tensor.components_eq_evaluate, hg.mixedTensor_apply]
  simp only [Function.comp_apply, Tensor.dual_coordinateBasis]
  rw [LinearMap.comp_apply]
  change b.dualBasis (P 0) (differential hχ hz (hg.mixed z _ _ _)) = _
  rw [hg.mixed_inChart hχ hz]
  simp only [coordinateBasis_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem mixed_smul (hg : SmoothMetric I g) (u v w : TangentSpace I p) (c : ℝ) :
    hg.mixed p (c • u) v w = c • hg.mixed p u v w ∧
    hg.mixed p u (c • v) w = c • hg.mixed p u v w ∧
    hg.mixed p u v (c • w) = c • hg.mixed p u v w := by
  simp only [mixed, map_smul, smul_apply, and_self]

end SmoothMetric

end Curvature
