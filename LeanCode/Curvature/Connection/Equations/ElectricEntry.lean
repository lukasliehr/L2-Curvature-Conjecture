import Curvature.Connection.KEvolution

/-!
# The electric entries of the curvature

For `st:massless-baseline:electric-skew` and `st:fd171-2:entry`. The entry
`E_ij = g(e_i,R(e_j,T)T)` is `𝓡(e_i,T,e_j,T)`, since the curvature tensor is symmetric under the
exchange of its two pairs. In particular the electric tensor is symmetric.
-/

open Manifold
open scoped ContDiff
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) (i j : Fin 3) (p : M)

private theorem electric_swapped : C.electric i j p =
    C.metric.four p (C.e j.succ p) (C.e 0 p) (C.e i.succ p) (C.e 0 p) := by
  rw [C.electric_F,C.four_eq_F,lower,Matrix.of_apply,sign_succ,one_mul]

/-- The entry `E_ij = 𝓡(e_i,T,e_j,T)`. -/
theorem electric_four : C.electric i j p =
    C.metric.four p (C.e i.succ p) (C.e 0 p) (C.e j.succ p) (C.e 0 p) := by
  rw [C.electric_swapped,C.metric.pair_symmetry]

/-- The electric entries are symmetric. -/
theorem electric_symm : C.electric i j p = C.electric j i p := by
  rw [C.electric_four,C.electric_swapped j i]

end Curvature.Connection.Setting
