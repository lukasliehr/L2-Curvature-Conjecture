import Curvature.Measure.Coarea.Background

/-!
# Positivity of the determinant in an arbitrary basis

`st:fm010-3:gram`. A basis identifies nonzero coordinate columns
with nonzero vectors. Apply the positive matrix determinant result
to the resulting coordinate form.
-/

open Module

namespace Curvature

theorem gram_det_positive {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) (B : LinearMap.BilinForm ℝ V)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    0 < (B.toMatrix b).det := by
  apply Coarea.positive_determinant
  · exact Matrix.IsSymm.ext fun i j => by
      rw [LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
      exact hs _ _
  · intro x hx
    rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    exact hp _ ((map_ne_zero_iff _ b.equivFun.symm.injective).mpr hx)

end Curvature
