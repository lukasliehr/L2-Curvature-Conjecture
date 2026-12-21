import Curvature.Initial.Structure.Reduction.Norm
import Curvature.Initial.Structure.Reduction.Scalar
import Curvature.Initial.Structure.Reduction.Dual

/-!
# One tensor for the two constraints

Lemma 49.14 (`st:initial-angular:reductions`). The residual is
a covector with its genuine ambient tensor norm. First identify
all its components in a single frame, then apply the array bound.
The divergence identity for the metric dual is
`Data.source_normal_identity` and allows arbitrary ambient fields.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Tensor
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g k : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} (e : Basis Spatial ℝ (TangentSpace 𝓘(ℝ,V) p))
    (he : Observer.OrthoFrame (g p).toBilinForm e)

local notation "I" => 𝓘(ℝ,V)
local notation "N" => normal g u
local notation "b₀" => finBasis ℝ V

include he in
theorem residual_components (hk : RegularOn b₀ ∞ (ofFormField k) U) (hp : p ∈ U) :
    (fun i => D.residual k p (e i)) = D.componentsP k e := by
  funext j
  rw [D.residual_expansion hk hp _ e he,D.scalar_pairing hk hp _ e he,
    D.componentsP_expansion e he hp]

theorem residual_bound (hk : RegularOn b₀ ∞ (ofFormField k) U) (hp : p ∈ U) :
    D.metric.tensorNorm ((oneFormEquiv _).symm (D.residual k p)) ≤ 324 *
      ((D.metric.tensorNorm (Tensor.ofFormField D.theta p) + √(g p (D.alpha p) (D.alpha p)) +
        D.metric.tensorNorm (Tensor.ofFormField k p)) *
          D.metric.tensorNorm (Tensor.covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
            (Tensor.ofFormField k) p) +
        D.metric.tensorNorm (Tensor.ofFormField k p) *
          D.metric.tensorNorm (D.metric.ricciJetTensor 0 p)) := by
  obtain ⟨e,he⟩ := D.metric.frame_three p D.dim
  rw [D.residual_norm_frame e he,D.residual_components e he hk hp]
  exact D.componentsP_bound k e he hp

end Curvature.Initial.LocalLevels.Data
