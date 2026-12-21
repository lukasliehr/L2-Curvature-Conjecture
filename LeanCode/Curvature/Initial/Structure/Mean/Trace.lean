import Curvature.Initial.LevelData.TraceSplit

/-!
# Differentiating the ambient mean curvature

Metric compatibility gives commutation with raising the second slot.
Tracing this slot against the first commutes with the covariant
derivative on the given open set.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

local notation "J" => 𝓘(ℝ,Plane)
open Tensor.WeightedContractions
namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)


theorem mean_tensor (p : M) :
    D.mean p = Tensor.scalarEquiv _ (tracePair (D.metric.flat p) (Tensor.ofFormField D.theta p)) := by
  letI := tangent_finite I p
  have he : Optical.bilinear (Tensor.ofFormField D.theta p) = (D.theta p).toBilinForm := by
    ext v w
    exact Optical.bilinear_ofBilinear _ _ _
  rw [tensor_trace D.metric, he]
  rfl

theorem smooth_mean : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ D.mean U := by
  have hs := D.metric.toSmoothMetric.smooth_raiseSlot (finBasis ℝ V) 0 (0 : Fin 1).succ
    (D.smooth_theta _)
  exact (Optical.smooth_scalar_value D.open_set (hs.contract 0 0)).congr
    (fun p _ => D.mean_tensor p)

theorem mean_derivative {p : M} (hp : p ∈ U) :
    normalAction g u D.mean p = Tensor.scalarEquiv _ (tracePair (D.metric.flat p)
      (Tensor.covAlong (finBasis ℝ V) D.metric.toSmoothMetric (normal g u)
        (Tensor.ofFormField D.theta) p)) := by
  let hg := D.metric.toSmoothMetric
  let b := finBasis ℝ V
  have ht := D.smooth_theta b
  have hs := hg.smooth_raiseSlot b 0 (0 : Fin 1).succ ht
  have H := Tensor.covAlong_scalar_value hg (normal g u) D.open_set hp (hs.contract 0 0)
  rw [Tensor.covAlong_contract hg _ D.open_set hp hs,
    Tensor.covAlong_raiseSlot hg _ D.open_set hp ht] at H
  rw [normalAction, funext D.mean_tensor]
  exact H.symm

end Data
end Curvature.Initial.LocalLevels
