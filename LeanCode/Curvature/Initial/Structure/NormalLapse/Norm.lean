import Curvature.Initial.Structure.Reduction
import Curvature.Initial.Structure.Commutator.Lapse

/-!
# The normal derivative of the shape norm

Lemma 53.7 (`st:PI-regx:Na-equation`).
Differentiate the squared length using the local tensor pairing\non the open set and the ambient metric.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)

open Tensor

theorem normSq_pair (p : M) :
    D.normSq p = metricPair (D.metric.flat p) 0 2
      (ofFormField D.theta p) (ofFormField D.theta p) := by
  letI := tangent_finite I p
  obtain ⟨e,he⟩ := D.ambient_frame p
  have H (i j) : D.metric.flat p (e i) (e j) = if i = j then 1 else 0 := he i j
  have hc (i j) : components e 0 2 (ofFormField D.theta p) (Fin.elim0,![i,j]) =
      D.theta p (e i) (e j) := by
    rw [components_eq_evaluate, ofFormField, ofBilinear_apply]
    rfl
  rw [normSq, LinearMap.trace_eq_matrix_trace ℝ e, metricPair_ortho H, Bochner.sum_rank_two]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (he.coord _ i).symm.trans ((D.metric.sharp_apply (D.thetaSq p (e i)) (e i)).trans ?_)
  rw [D.thetaSq_apply]
  refine (he.squared (D.shape p (e i))).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : e.repr (D.shape p (e i)) j = D.theta p (e i) (e j) :=
    (he.coord _ j).symm.trans (D.shape_lower p _ _)
  rw [h, sq]

theorem normSq_smooth : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ D.normSq U := by
  have ht := D.smooth_theta (finBasis ℝ V)
  exact (Optical.smooth_metricPair_on D.metric.toSmoothMetric D.open_set ht ht).congr
    (fun p _ => D.normSq_pair p)

theorem normal_normSq {p : M} (hp : p ∈ U) :
    normalAction g u D.normSq p = 2 * D.thetaNormalPair p := by
  letI := tangent_finite I p
  obtain ⟨e,he⟩ := D.ambient_frame p
  have H (i j) : D.metric.flat p (e i) (e j) = if i = j then 1 else 0 := he i j
  have ht := D.smooth_theta (finBasis ℝ V)
  rw [normalAction, Curvature.act, funext D.normSq_pair,
    Reduction.pairing_on D.metric.toSmoothMetric D.open_set ht ht hp,
    thetaNormalPair, covAlong, two_mul]
  refine congrArg (· + _) ?_
  rw [metricPair_ortho H, metricPair_ortho H]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Data
end Curvature.Initial.LocalLevels
