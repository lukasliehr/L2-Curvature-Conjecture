import Curvature.Initial.Structure.Mean.Trace
import Curvature.Initial.Structure.Mean.Frames
import Curvature.Initial.Structure.NormalSlots.Basic

/-!
# Tracing the normal Riccati equation

Part (d) of `st:initial-angular:structure`. The two tangential curvature
entries sum to the ambient normal Ricci curvature by the signed
hypersurface identities.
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


theorem normal_mean {p : M} (hp : p ∈ U) :
    normalAction g u D.mean p =
      LinearMap.trace ℝ _ ((D.metric.flat p).symm.toLinearMap.comp (D.normalTheta p)) := by
  letI := tangent_finite I p
  rw [D.mean_derivative hp, tensor_trace D.metric, normalTheta,
    Tensor.covariantDerivative_insert]
  rfl

theorem mean_evolution (s : ℝ) (x : level U u s)
    (h₀ : D.normalTheta x.val (normal g u x.val) (normal g u x.val) = 0)
    (h :
      letI := (D.embedded s).charted
      ∀ v w, D.normalTheta x.val (D.incl s x v) (D.incl s x w) +
        (lapse g u x.val)⁻¹ * Tensor.evaluate Fin.elim0 ![v,w] (D.leafHessian s (lapse g u) x) +
        D.thetaSq x.val (D.incl s x v) (D.incl s x w) +
        D.metric.four x.val (normal g u x.val) (D.incl s x v)
          (normal g u x.val) (D.incl s x w) = 0) :
    normalAction g u D.mean x.val = -(lapse g u x.val)⁻¹ * D.leafLaplace s (lapse g u) x -
      D.normSq x.val - D.metric.ricciValue x.val (normal g u x.val) (normal g u x.val) := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  obtain ⟨e,he⟩ := D.exists_frame s x
  have H := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => h (e i) (e i))
  have hr : (∑ i, D.metric.four x.val (normal g u x.val) (D.incl s x (e i))
      (normal g u x.val) (D.incl s x (e i))) =
      D.metric.ricciValue x.val (normal g u x.val) (normal g u x.val) :=
    (D.hypersurface s).electric_trace e he
  rw [D.normal_mean x.property.1, D.trace_tangent s x _ h₀ e he,
    D.leafLaplace_ortho s x _ e he, D.normSq_tangent s x e he, ← hr]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  linarith only [H]

end Data
end Curvature.Initial.LocalLevels
