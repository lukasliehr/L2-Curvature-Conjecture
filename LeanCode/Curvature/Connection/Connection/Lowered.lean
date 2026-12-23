import Curvature.Connection.Connection.Traces

/-!
# The Coulomb condition in lowered entries

The Coulomb condition of `st:connection:connection`, written with the lowered entries
`(A_μ)_{αβ} = g(D_{e_μ}e_β,e_α)` and the frame derivatives of the spatial connection.
-/

open Manifold IsManifold
open scoped ContDiff
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- Lowering does not change an entry with a spatial first index. -/
theorem lower_succ (U : Mat) (j : Fin 3) (β : Fin 4) : lower U j.succ β = U j.succ β := by
  change sign j.succ * _ = _
  rw [sign_succ,one_mul]

/-- The Coulomb condition with the lowered connection entries. -/
theorem coulomb_lower : C.Coulomb ↔ ∀ (p : M) (j l : Fin 3),
    ∑ i : Fin 3, D I (C.e i.succ) (fun q => lower (C.A i.succ q) j.succ l.succ) p -
      ∑ i : Fin 3, ∑ m : Fin 3, lower (C.A i.succ p) m.succ i.succ *
        lower (C.A m.succ p) j.succ l.succ = 0 := by
  rw [C.coulomb_iff]
  refine forall_congr' fun p => forall_congr' fun j => forall_congr' fun l => ?_
  rw [Finset.sum_sub_distrib]
  have h (i : Fin 3) : C.Aform p (C.spatialDerivative p (C.e i.succ p) i) j.succ l.succ =
      ∑ m : Fin 3, C.A i.succ p m.succ i.succ * C.A m.succ p j.succ l.succ := by
    rw [C.spatialDerivative_eq,map_sum,Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul,Matrix.smul_apply,smul_eq_mul]
    rfl
  simp only [h,lower_succ]
  rfl

end Curvature.Connection.Setting
