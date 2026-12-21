import Curvature.Initial.Structure.Reduction
import Curvature.Initial.Structure.Commutator.Lapse

/-!
# The differentiated constraints in the normal source

Lemma 53.7 (`st:PI-regx:Na-equation`).
Differentiating the normal argument of the divergence\none-form contributes the acceleration.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Tensor

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ}
    (D : Data g U u) (k : BilinearField 𝓘(ℝ,V) M) {p : M}

theorem constraint_source
    (hk : RegularOn (finBasis ℝ V) ∞ (ofFormField k) U) (hp : p ∈ U) :
    oneFormEquiv _ (D.divergenceTensor (D.sourceTensor k) p) (normal g u p) =
      D.FD k p - D.divK k p (D.alpha p) + D.residual k p (normal g u p) := by
  have hd := smooth_covariantDerivative D.metric.toSmoothMetric D.open_set hk
  have hj : RegularOn (finBasis ℝ V) ∞ (D.divKTensor k) U :=
    (D.metric.toSmoothMetric.smooth_raiseSlot (finBasis ℝ V) 0 (0 : Fin 2).succ hd).contract 0 0
  have he := covAlong_oneForm D.metric.toSmoothMetric (normal g u)
    D.open_set hp hj D.smooth_normal
  simp only [residual,FD,normalAction,divK,alpha,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,ContinuousLinearMap.coe_coe,he]
  unfold Curvature.act
  ring

end Curvature.Initial.LocalLevels.Data
