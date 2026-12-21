import Curvature.Initial.Structure.Reduction.Components

/-!
# The norm of the component expansion

Express the curvature terms of `st:initial-angular:reductions`
in the same frame as the differentiated normal. No preferred
direction among the frame vectors is required.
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

open DivCurl (arrayNorm)

include he in
theorem residual_norm_frame :
    D.metric.tensorNorm ((oneFormEquiv _).symm (D.residual k p)) =
      arrayNorm (fun i => D.residual k p (e i)) := by
  have hh : ∀ i j, D.metric.flat p (e i) (e j) = if i = j then 1 else 0 := he
  rw [IsRiemannian.tensorNorm,DivCurl.tensorNorm_eq_arrayNorm hh,arrayNorm,arrayNorm,
    Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  simp only [DivCurl.sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0,
    oneForm_component,LinearEquiv.apply_symm_apply,Fin.cons_zero]

include he in
theorem componentsP_expansion (hp : p ∈ U) (j : Spatial) :
    D.componentsP k e j =
      (∑ i, ∑ l, k p (e i) (e l) * Optical.value
        (covariantDerivative b₀ D.metric.toSmoothMetric (ofFormField k) p) ![e j,e i,e l]) +
      ∑ i, (Optical.value (covariantDerivative b₀ D.metric.toSmoothMetric (ofFormField k) p)
        ![D.metric.vectorDerivative N p (e i),e i,e j] -
        (k p (D.metric.mixed p (e i) (N p) (e i)) (e j) +
         k p (e i) (D.metric.mixed p (e i) (N p) (e j)))) := by
  rw [componentsP,Curvature.Initial.Reduction.residual,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.derivative_sum_normal e he hp,D.two_slots_sum e he,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← add_sub_assoc]
  rfl

end Curvature.Initial.LocalLevels.Data
