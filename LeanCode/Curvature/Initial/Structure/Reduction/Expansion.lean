import Curvature.Initial.Structure.Reduction.Commutation
import Curvature.Initial.Structure.Sources.Symmetry
import Curvature.Introduction.Size.Ricci
import Curvature.Geometry.DifferentialBianchi

/-!
# The scalar and commutator terms in the combined divergence

First part of `st:initial-angular:reductions`. Contracted Bianchi
accounts for the Ricci summand. We keep the scalar derivatives
separate before applying the squared tensor norm product rule.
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

theorem ricci_trace (Y : TangentSpace I p) (e : Basis ι ℝ (TangentSpace I p))
    (he : Observer.OrthoFrame (g p).toBilinForm e) :
    oneFormEquiv _ (D.divergenceTensor (D.metric.ricciJetTensor 0) p) Y =
      1/2 * mvfderiv I D.metric.toSmoothMetric.scalar p Y := by
  letI := tangent_finite I p
  have hh := D.metric.toSmoothMetric.contracted_bianchi_smooth e Y
  have hg : (Matrix.of fun i j => g p (e i) (e j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact he i j
  dsimp only at hh
  rw [hg,inv_one] at hh
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at hh
  rw [D.divergenceTensor_frame _ p Y e he,← D.metric.toSmoothMetric.ricciJetTensor_succ b₀ 0]
  simp only [SmoothMetric.ricciJetTensor,← covariant_apply,LinearEquiv.apply_symm_apply]
  exact hh

theorem source_trace (hk : RegularOn b₀ ∞ (ofFormField k) U) (hp : p ∈ U)
    (Y : TangentSpace I p) (e : Basis ι ℝ (TangentSpace I p))
    (he : Observer.OrthoFrame (g p).toBilinForm e) :
    oneFormEquiv _ (D.divergenceTensor (D.sourceTensor k) p) Y =
      oneFormEquiv _ (D.divergenceTensor (D.normalKTensor k) p) Y +
        1/2 * mvfderiv I D.metric.toSmoothMetric.scalar p Y := by
  letI := tangent_finite I p
  have hr := D.metric.toSmoothMetric.regular_ricciJetTensor
    (chartExtensions_of_smooth contMDiff_id) (finBasis ℝ V) 0
  have hc : RegularOn b₀ ∞ (D.metric.ricciJetTensor 0) U :=
    Optical.regular_mono (IsometricPullback.regular_of_coarea _ hr) (subset_univ _)
  have hn : RegularOn b₀ ∞ (D.normalKTensor k) U :=
    smooth_covAlong H D.open_set D.smooth_normal hk
  rw [← D.ricci_trace Y e he,D.divergenceTensor_frame _ p Y e he,
    D.divergenceTensor_frame _ p Y e he,D.divergenceTensor_frame _ p Y e he,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let X : TangentField V M := fun _ => e i
  have hh := covAlong_add H X D.open_set hp hn hc
  simp only [covAlong,← covariantDerivative_insert] at hh
  have h := congrArg (evaluate Fin.elim0 ![e i,Y]) hh
  rw [map_add] at h
  change Optical.value _ ![e i,Y] = Optical.value _ ![e i,Y] + Optical.value _ ![e i,Y] at h
  rw [Optical.value_insert,Optical.value_insert,Optical.value_insert] at h
  exact h

theorem residual_expansion (hk : RegularOn b₀ ∞ (ofFormField k) U) (hp : p ∈ U)
    (Y : TangentSpace I p) (e : Basis ι ℝ (TangentSpace I p))
    (he : Observer.OrthoFrame (g p).toBilinForm e) :
    D.residual k p Y =
    1/2 * (mvfderiv I D.metric.toSmoothMetric.scalar p Y - mvfderiv I (D.energy k) p Y) +
    ∑ i, (Optical.value (covariantDerivative b₀ H (ofFormField k) p)
      ![D.metric.vectorDerivative N p (e i),e i,Y] -
      (k p (D.metric.toSmoothMetric.mixed p (e i) (N p) (e i)) Y +
        k p (e i) (D.metric.toSmoothMetric.mixed p (e i) (N p) Y))) := by
  rw [← D.contracted_commutator hk hp Y e he]
  simp only [residual,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.coe_coe,D.source_trace hk hp Y e he]
  ring

end Curvature.Initial.LocalLevels.Data
