import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Acting on a single Euclidean array slot

Part 7, `st:xb-039:array-slot`. Group all remaining indices into
the first factor. The index types are arbitrary finite types, so
the estimates include empty slots and the zero-dimensional spaces.
-/

noncomputable section

namespace Curvature.Atoms.ArraySlot

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- Fibrewise application with the flattened Euclidean array norm. -/
def apply (J : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ ν)
    (z : EuclideanSpace ℝ (ι × μ)) : EuclideanSpace ℝ (ι × ν) :=
  WithLp.toLp 2 fun ai => J (WithLp.toLp 2 fun j => z (ai.1,j)) ai.2

def row (z : EuclideanSpace ℝ (ι × μ)) (i : ι) : EuclideanSpace ℝ μ :=
  WithLp.toLp 2 fun j => z (i,j)

omit [Fintype ι] [Fintype μ] [Fintype ν] in
theorem row_apply (J : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ ν)
    (z : EuclideanSpace ℝ (ι × μ)) (i : ι) : row (apply J z) i = J (row z i) := rfl

theorem norm_sq (z : EuclideanSpace ℝ (ι × μ)) :
    ‖z‖^2 = ∑ i, ‖row z i‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  rfl

theorem array_slot (J : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ ν)
    (z : EuclideanSpace ℝ (ι × μ)) : ‖apply J z‖ ≤ ‖J‖ * ‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq,mul_pow,norm_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [row_apply,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm _) 2

theorem reindex (e : ι ≃ κ) (z : EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ κ)
    (he : ∀ i, w (e i) = z i) : ‖w‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  exact (Fintype.sum_equiv e _ _ fun i => by rw [he]).symm

theorem orthogonal (J : EuclideanSpace ℝ μ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ν)
    (z : EuclideanSpace ℝ (ι × μ)) :
    ‖apply J.toLinearIsometry.toContinuousLinearMap z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,norm_sq]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (J.norm_map (row z i))

end Curvature.Atoms.ArraySlot
