import Curvature.Geometry.TensorEvaluation
import Curvature.Initial.Structure.Sources

/-!
# Pointwise contractions in the lapse equation

Lemma 53.7 (`st:PI-regx:Na-equation`). Use the ambient metric for
the normal derivative. This only uses the unit length of the
normal and the pointwise tensors, before any constraint equation.
-/

open Module Set IsManifold Manifold
open scoped ContDiff Manifold Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data
open Tensor

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)
local notation "N" => normal g u
local notation "∇₀" => covariantDerivative (finBasis ℝ V) D.metric.toSmoothMetric
set_option backward.isDefEq.respectTransparency false

theorem covAlong_normal_le (hp : p ∈ U) {d : ℕ} (T : Field V M 0 d) :
    D.metric.tensorNorm (covAlong (finBasis ℝ V) D.metric.toSmoothMetric N T p) ≤
      D.metric.tensorNorm (∇₀ T p) := by
  have h := D.metric.insert_le (∇₀ T p) (N p)
  rw [covariantDerivative_insert,D.unit hp,Real.sqrt_one,one_mul] at h
  exact h

theorem thetaNormalPair_le (hp : p ∈ U) :
    |D.thetaNormalPair p| ≤ D.metric.tensorNorm (ofFormField D.theta p) *
      D.metric.tensorNorm (∇₀ (ofFormField D.theta) p) := by
  unfold thetaNormalPair
  exact (D.metric.abs_tensorPair_le _ _).trans
    (mul_le_mul_of_nonneg_left (D.covAlong_normal_le hp _) (Real.sqrt_nonneg _))

theorem combined_le (k : BilinearField I M) (hp : p ∈ U) (v w : TangentSpace I p) :
    |D.combined k p v w| ≤
      (D.metric.tensorNorm (∇₀ (ofFormField k) p) +
        D.metric.tensorNorm (D.metric.ricciJetTensor 0 p)) * √(g p v v) * √(g p w w) := by
  letI := tangent_finite I p
  rw [combined,Optical.bilinear_apply,Optical.value,sourceTensor,Pi.add_apply,map_add,
    add_mul,add_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ (D.metric.eval_two_le _ _ _))
  exact (D.metric.eval_two_le _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (D.covAlong_normal_le hp _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

end Curvature.Initial.LocalLevels.Data
