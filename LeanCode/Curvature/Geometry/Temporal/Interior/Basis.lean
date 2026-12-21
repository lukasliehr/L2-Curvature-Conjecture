import Curvature.Geometry.Temporal.Notation
import Curvature.Harmonic.Laplacian

/-!
# Positive spatial Gram matrices

For `st:fd010-1:normal-velocity`, convert positivity on label vectors
to the matrix condition used for the inverse metric and traces. This
holds also at both included ends.
-/

open Filter Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (P : Parametrization I g J t F) (h : Space I g J t)
    {χ : OpenPartialHomeomorph N X} {z : Model}

include P h

theorem G_posDef (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target) :
    (P.G χ z).PosDef := by
  rw [G,← Harmonic.gram_metricMatrix]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.isHermitian_iff_isSymm]
    apply Matrix.IsSymm.ext
    intro i j
    rw [Chart.gram_apply,Chart.gram_apply]
    exact ((P.riemannian h ⟨z.1,hz.1⟩).toSmoothMetric.chart_metric hχ).symm _ hz.2 _ _
  · intro x hx
    rw [star_trivial, Chart.gram, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    exact P.label_metric_positive h hχ hz _
      ((map_ne_zero_iff _ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equivFun.symm.injective).mpr hx)

end Curvature.Temporal.Parametrization
