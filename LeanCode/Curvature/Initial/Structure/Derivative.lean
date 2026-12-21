import Curvature.Initial.Structure.Derivative.Chart

/-!
# The derivative of the restricted second fundamental form

For `st:initial-angular:structure` (e), the lower tensor slots
are the derivative direction followed by the two arguments of
the restricted form. The connection is the induced metric
connection of the same regular level.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)

local notation "J" => 𝓘(ℝ,Plane)

theorem derivativeTheta_eq (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    letI := (D.embedded s).manifold
    ∀ v w z : TangentSpace J x,
      Tensor.evaluate Fin.elim0 ![v,w,z] (D.derivativeTheta s x) =
        (D.hypersurface s).derivative x v w z := by
  letI := (D.embedded s).charted
  letI := (D.embedded s).manifold
  intro v w z
  have hχ := chart_mem_maximalAtlas («I» := J) (n := ∞) x
  have hx := (chartAt Plane x).map_source (mem_chart_source Plane x)
  have hh := (((D.hypersurface s).form_smooth hχ).contDiffAt
    ((chartAt Plane x).open_target.mem_nhds hx)).differentiableAt (by simp)
  rw [derivativeTheta,← D.form_eq s]
  exact Derivative.form_derivative (finBasis ℝ Plane) (D.riemannian s).toSmoothMetric
    x hh v w z

end Curvature.Initial.LocalLevels.Data
