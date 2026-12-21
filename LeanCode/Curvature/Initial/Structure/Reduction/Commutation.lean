import Curvature.Initial.Structure.Reduction.Commutation.Slots
import Curvature.Initial.Structure.Reduction.Commutation.Trace
import Curvature.Tensor.Derivative.Second

/-!
# Contracting the Hessian commutator in the normal source

For `st:initial-angular:reductions`, the ambient connection
differentiates the inserted normal as well as the covariant
three-tensor. The derivative of the first-slot trace has the
opposite order of the two derivative slots.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Tensor

variable {V M ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g k : BilinearField 𝓘(ℝ,V) M} {U : Set M} {p : M} {u : M → ℝ}
    (D : Data g U u) [Fintype ι] [DecidableEq ι]

local notation "I" => 𝓘(ℝ,V)
local notation "b₀" => finBasis ℝ V
local notation "H" => D.metric.toSmoothMetric
local notation "N" => normal g u

theorem normalK_derivative (hk : RegularOn b₀ ∞ (ofFormField k) U) (hp : p ∈ U)
    (X Y Z : TangentSpace I p) :
    Optical.value (covariantDerivative b₀ H (D.normalKTensor k) p) ![X,Y,Z] =
      Optical.value (covariantDerivative b₀ H (ofFormField k) p)
        ![D.metric.vectorDerivative N p X,Y,Z] +
      Optical.value (covariantDerivative b₀ H (covariantDerivative b₀ H (ofFormField k)) p)
        ![X,N p,Y,Z] := by
  letI := tangent_finite I p
  let A := covariantDerivative b₀ H (ofFormField k)
  let W : TangentField V M := fun _ => X
  have he : (fun q => Tensor.insert 0 (N q) (A q)) = D.normalKTensor k :=
    funext fun _ => covariantDerivative_insert _ _ _ _ _
  have hh := covAlong_insert H D.open_set hp (smooth_covariantDerivative H D.open_set hk)
    W D.smooth_normal
  change covAlong b₀ H W (fun q => Tensor.insert 0 (N q) (A q)) p =
    Tensor.insert 0 (D.metric.toSmoothMetric.cov W N p) (A p) + Tensor.insert 0 (N p) (covAlong b₀ H W A p) at hh
  rw [he,covAlong,covAlong,← covariantDerivative_insert,← covariantDerivative_insert] at hh
  have h := congrArg (evaluate Fin.elim0 ![Y,Z]) hh
  rw [map_add] at h
  change Optical.value _ ![Y,Z] = Optical.value _ ![Y,Z] + Optical.value _ ![Y,Z] at h
  rw [Optical.value_insert,Optical.value_insert,Optical.value_insert,Optical.value_insert] at h
  exact h

theorem contracted_commutator (hk : RegularOn b₀ ∞ (ofFormField k) U) (hp : p ∈ U)
    (Y : TangentSpace I p) (e : Basis ι ℝ (TangentSpace I p))
    (he : Observer.OrthoFrame (g p).toBilinForm e) :
    oneFormEquiv _ (D.divergenceTensor (D.normalKTensor k) p) Y -
      oneFormEquiv _ (covAlong b₀ H N (D.divKTensor k) p) Y =
    ∑ i, (Optical.value (covariantDerivative b₀ H (ofFormField k) p)
      ![D.metric.vectorDerivative N p (e i),e i,Y] -
      (k p (D.metric.toSmoothMetric.mixed p (e i) (N p) (e i)) Y + k p (e i) (D.metric.toSmoothMetric.mixed p (e i) (N p) Y))) := by
  letI := tangent_finite I p
  have ht := Reduction.cov_trace H D.open_set hp (smooth_covariantDerivative H D.open_set hk) N
  rw [D.divergenceTensor_frame _ p Y e he]
  unfold divKTensor divergenceTensor
  rw [ht,
    Reduction.frame_trace H _ Y e he,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Reduction.slots H D.open_set hp hk (e i) (N p) (e i) Y
  change Optical.value _ ![e i,e i,Y] - Optical.value _ ![e i,e i,Y] = _
  rw [D.normalK_derivative hk hp,covAlong,← covariantDerivative_insert,Optical.value_insert,
    add_sub_assoc]
  exact congrArg (_ + ·) h

end Curvature.Initial.LocalLevels.Data
