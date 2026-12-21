import Curvature.Geometry.Temporal.Endpoints.Trace
import Curvature.Geometry.Temporal.Endpoints.Evolution
import Curvature.Geometry.Temporal.Spatial

/-!
# Evolution of the inverse metric and mean curvature on an interval

Lemma 10.49. The trace of the electric part uses the full ambient
tangent space on every leaf. The within-derivative of the trace follows
from the two matrix equations, before any vacuum assumption.

See `st:fd010-1:normal-velocity`, `st:geometry:normal-parametrization-identities`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)
open AlongMap (part)
open NormalEvolution (time space contract connection hessian laplacian normSq)
open Parameter (OnBoxes Regular)

namespace Parametrization
open Sobolev (axis)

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
    (hχ : χ ∈ maximalAtlas S ∞ N) (hz : z ∈ J.carrier ×ˢ χ.target)

include hχ hz

theorem electric_trace :
    contract (P.G χ z) (P.electricMatrix h χ z) = P.normalRicci h χ z := by
  let s : J := ⟨z.1,hz.1⟩
  let x := χ.symm z.2
  let v (i : Fin 3) := mfderiv S I (ambient F z.1) x (mfderiv S S χ.symm z.2 (axis i))
  exact NormalEvolution.electric_trace (p := inLabels F χ z)
    (T := normal I g t (inLabels F χ z)) (v := v) (G := P.G χ z)
    h.slab.metric.toSmoothMetric h.slab.dimension (h.slab.unit _)
    (fun i => (P.spacelike h s).normal x (mfderiv S S χ.symm z.2 (axis i)))
    (P.G_posDef h hχ hz) (fun _ _ => rfl)

theorem trace_evolution :
    (∀ i j, HasDerivWithinAt (fun r => (P.G χ (r,z.2))⁻¹ i j)
      (2*P.n χ z * ((P.G χ z)⁻¹ * P.K h χ z * (P.G χ z)⁻¹) i j) J.carrier z.1) ∧
    HasDerivWithinAt (fun r => contract (P.G χ (r,z.2)) (P.K h χ (r,z.2)))
      (-laplacian (P.G χ) (P.n χ) z + P.n χ z * normSq (P.G χ z) (P.K h χ z) +
        P.n χ z * P.normalRicci h χ z) J.carrier z.1 :=
  Endpoints.trace_within (G := fun r => P.G χ (r,z.2)) (K := fun r => P.K h χ (r,z.2))
    (n := P.n χ z) («S» := hessian (P.G χ) (P.n χ) z) (E := P.electricMatrix h χ z)
    hz.1 (P.G_posDef h hχ hz) (P.gauss_K_symm h hχ hz)
    (P.metric_time h hχ hz) (P.second_time h hχ hz) (P.electric_trace h hχ hz)

theorem mean_time :
    let s : J := ⟨z.1,hz.1⟩
    let x := χ.symm z.2
    HasDerivWithinAt (fun r => contract (P.G χ (r,z.2)) (P.K h χ (r,z.2)))
      (-Harmonic.laplacian (P.riemannian h s) (lapse I g t ∘ ambient F s) x +
        P.n χ z * Initial.normSq (P.riemannian h s) (P.second h s) x +
        P.n χ z * P.normalRicci h χ z) J.carrier z.1 := by
  have H := (P.trace_evolution h hχ hz).2
  rw [P.laplacian_spatial h hχ hz,P.normSq_spatial h hχ hz] at H
  exact H

end Parametrization
end Curvature.Temporal
