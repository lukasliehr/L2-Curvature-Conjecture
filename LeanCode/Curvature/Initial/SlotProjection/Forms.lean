import Curvature.Initial.SlotProjection.Metric
import Curvature.Tensor.Bilinear

/-!
# Orthogonal projection in an inner-product space

Lemma 53.1 (`st:xb-067:slot-projection`). Recover the ordinary
orthonormal component sums for multilinear forms and mixed tensors
from their intrinsic metric pairings.
-/

open Module
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SlotProjection

open Tensor

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {r s : ℕ} {N : E}

/-- Algebraic lowering by the real inner product. -/
def flat (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃ₗ[ℝ] Dual ℝ E :=
  LinearMap.BilinForm.toDual (innerₗ E)
    ⟨fun _ h => (inner_self_eq_zero (𝕜 := ℝ)).mp (h _),
      fun _ h => (inner_self_eq_zero (𝕜 := ℝ)).mp (h _)⟩

theorem flat_apply (x y : E) : flat E x y = ⟪x,y⟫ := rfl

theorem projection_apply (N x : E) :
    orthogonal (flat E) N x = x - ⟪x,N⟫ • N := by
  rw [orthogonal_apply,flat_apply,real_inner_comm]

private theorem flat_unit (hN : ‖N‖ = 1) : flat E N N = 1 := by
  rw [flat_apply,real_inner_self_eq_norm_sq,hN,one_pow]

private theorem flat_symm (x y : E) : flat E x y = flat E y x := real_inner_comm y x

private theorem flat_positive (x : E) (hx : x ≠ 0) : 0 < flat E x x :=
  real_inner_self_pos.mpr hx

theorem norm_projection_sq (hN : ‖N‖ = 1) (x : E) :
    ‖x - ⟪x,N⟫ • N‖ ^ 2 = ‖x‖ ^ 2 - |⟪x,N⟫| ^ 2 := by
  rw [← projection_apply,← real_inner_self_eq_norm_sq,← flat_apply,
    orthogonal_sq flat_symm (flat_unit hN),flat_apply,real_inner_self_eq_norm_sq,
    flat_apply,real_inner_comm N x,sq_abs]

private theorem pair_sum [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) (T : Tensor E r s) :
    metricPair (flat E) r s T T = ∑ I, components b.toBasis r s T I ^ 2 := by
  classical
  have he (i j) : flat E (b.toBasis i) (b.toBasis j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  rw [metricPair_ortho he]
  simp only [sq]

/-- All upper and lower index tuples are counted in the same frame. -/
theorem mixed_projection_sq_le [DecidableEq ι] (hN : ‖N‖ = 1) (b : OrthonormalBasis ι ℝ E)
    (A : Finset (Fin r)) (B : Finset (Fin s)) (T : Tensor E r s) :
    (∑ I, components b.toBasis r s (project (orthogonal (flat E) N) A B T) I ^ 2) ≤
      ∑ I, components b.toBasis r s T I ^ 2 := by
  rw [← pair_sum,← pair_sum]
  exact project_pair_le A B flat_symm flat_positive (flat_unit hN) T

/-- The selected arguments of any real multilinear form can be
projected, with no dimension or rank factor. -/
theorem form_projection_sq_le (hN : ‖N‖ = 1) (b : OrthonormalBasis ι ℝ E)
    (A : Finset (Fin s)) (T : MultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    (∑ I : Fin s → ι, T (fun i =>
      if i ∈ A then b (I i) - ⟪b (I i),N⟫ • N else b (I i)) ^ 2) ≤
      ∑ I : Fin s → ι, T (b ∘ I) ^ 2 := by
  classical
  let F := (covariantEquiv E s).symm T
  have h := mixed_projection_sq_le hN b ∅ A F
  simp only [Tensor.Index,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0] at h
  have hu (u : Fin 0 → Dual ℝ E) (z : Fin s → E) : evaluate u z F = T z := by
    rw [← covariant_apply]
    exact congrArg (fun S => S z) ((covariantEquiv E s).apply_symm_apply T)
  have he (I : Fin s → ι) :
      (fun i => selected (orthogonal (flat E) N) A i ((b.toBasis ∘ I) i)) =
        fun i => if i ∈ A then b (I i) - ⟪b (I i),N⟫ • N else b (I i) := by
    funext i
    by_cases h : i ∈ A <;> simp [selected,h,projection_apply]
  simp only [components_eq_evaluate,evaluate_project,hu,he] at h
  exact h

end Curvature.Initial.SlotProjection
