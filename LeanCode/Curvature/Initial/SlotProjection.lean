import Curvature.Initial.SlotProjection.Forms
import Curvature.Initial.LocalLevels.Basic

/-!
# Tangential projections in the ambient tensor norm

Lemma 53.1 (`st:xb-067:slot-projection`) specialized to the regular
level geometry used in `st:fd067-2:curvature`. The differentiating
slot and both value slots of ∇θ may be projected independently.
-/

open Module Set IsManifold Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {r s : ℕ}

theorem slot_projection_le (hp : p ∈ U) (A : Finset (Fin r)) (B : Finset (Fin s))
    (T : Tensor (TangentSpace 𝓘(ℝ,V) p) r s) :
    D.metric.tensorNorm (SlotProjection.project (proj g u p).toLinearMap A B T) ≤
      D.metric.tensorNorm T := by
  letI := tangent_finite 𝓘(ℝ,V) p
  have he : (proj g u p).toLinearMap =
      SlotProjection.orthogonal (D.metric.flat p) (normal g u p) := LinearMap.ext fun _ => rfl
  rw [he]
  exact SlotProjection.project_le A B (L := D.metric.flat p) (N := normal g u p)
    (D.metric.symm p) (D.metric.positive p) (D.unit hp) T

end Curvature.Initial.LocalLevels.Data
