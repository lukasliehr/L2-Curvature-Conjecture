import Curvature.Connection.Setting.Basic
import Curvature.DivCurl.Notation.Components
import Curvature.Geometry.BorelNorm.Jets
import Curvature.Geometry.ObserverTensor

/-!
# The length of the curvature in an adapted frame

The spacetime curvature has a length for the positive metric `𝐠 + 2T♭⊗T♭`. In an adapted
orthonormal frame it is the Euclidean length of the array of all ordered entries, and exchanging
the two index pairs does not change it.
-/

open Module Set IsManifold Manifold
open scoped ContDiff
noncomputable section

namespace Curvature.Connection.Setting

open DivCurl (sum_tuples_succ)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) (p : M)

/-- The first frame vector is a unit timelike vector. -/
theorem unit_zero : g p (C.e 0 p) (C.e 0 p) = -1 := by
  rw [C.gram,if_pos rfl,sign_zero]

/-- The curvature length for the observer metric of T is the length of the array of the frame
entries `g(R(e_α,e_β)e_δ,e_γ)`. -/
theorem curvature_length : letI := IsManifold.of_le (I := I) (M := M) (m := 1) (n := ∞) (by simp)
    C.metric.observerNorm (C.unit_zero p) (C.metric.toSmoothMetric.jetTensor 0 p) ^ 2 =
      ∑ a : Fin 4 × Fin 4 × Fin 4 × Fin 4, C.metric.toSmoothMetric.four p
        (C.e a.1 p) (C.e a.2.1 p) (C.e a.2.2.1 p) (C.e a.2.2.2 p) ^ 2 := by
  letI := IsManifold.of_le (I := I) (M := M) (m := 1) (n := ∞) (by simp)
  letI := tangent_finite I p
  rw [C.metric.observerNorm_sq,C.metric.observerSquared_ortho (C.unit_zero p) (C.orthonormal p) rfl,
    Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  have h (J : Fin 4 → Fin 4) : Tensor.components (C.frame p) 0 4
      (C.metric.toSmoothMetric.jetTensor 0 p) (Fin.elim0,J) = C.metric.toSmoothMetric.four p
        (C.e (J 0) p) (C.e (J 1) p) (C.e (J 2) p) (C.e (J 3) p) := by
    rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,SmoothMetric.jetTensor]
    erw [LinearEquiv.apply_symm_apply]
    rw [SmoothMetric.four]
    refine congrArg (C.metric.toSmoothMetric.jet 0 p) (funext fun i => ?_)
    fin_cases i <;> rfl
  simp only [Fintype.sum_prod_type]
  erw [sum_tuples_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [sum_tuples_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [sum_tuples_succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [sum_tuples_succ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_subsingleton _ Fin.elim0]
  exact congrArg (· ^ 2) (h _)

end Curvature.Connection.Setting
