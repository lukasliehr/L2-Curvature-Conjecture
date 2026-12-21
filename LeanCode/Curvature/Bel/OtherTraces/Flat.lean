import Curvature.Bel.Region

/-!
# The comparison metric as a duality

Lemmas 19.43–19.44 (`st:fd021-1:graph-input`, `st:fd021-1:other-traces`).
Use only pointwise nondegeneracy and symmetry on the allowed chart side.
-/

open Module
noncomputable section

namespace Curvature.Bel.Region

variable (R : Region) {p : ChartPoint}

theorem nondegenerate (hp : p ∈ R.O) : (R.g p).toBilinForm.Nondegenerate := by
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    (B := (R.g p).toBilinForm) basis).mpr (Chart.gram_det_ne_zero (R.invertible hp) basis)

def flat (hp : p ∈ R.O) : ChartPoint ≃ₗ[ℝ] Dual ℝ ChartPoint :=
  (R.g p).toBilinForm.toDual (R.nondegenerate hp)

theorem flat_apply (hp : p ∈ R.O) (X Y : ChartPoint) : R.flat hp X Y = R.g p X Y := rfl

end Curvature.Bel.Region
