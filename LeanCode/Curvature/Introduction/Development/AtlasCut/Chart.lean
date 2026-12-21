import Curvature.Introduction.Development.Atlas
import Curvature.Geometry.IsometricPullbacks.Charts

/-!
# Pulling an end chart through a leaf diffeomorphism

Step 4 of `st:main:restriction`. Both pullbacks have exactly the old
Cartesian components on the full open exterior. The total representatives
outside that exterior play no role.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.EndChart
open Harmonic (X)
open Weighted (exterior vol)

local notation "S" => 𝓘(ℝ,X)
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace X N] [IsManifold S ∞ N]
    (c : EndChart M) (e : N ≃ₘ^∞⟮S,S⟯ M)

/-- Compose an end chart with a diffeomorphism of its carrier. -/
def pull : EndChart N where
  core := e ⁻¹' c.core
  compact := e.toHomeomorph.isCompact_preimage.mpr c.compact
  chart := IsometricPullback.chart e c.chart
  source := by rw [IsometricPullback.chart_source,c.source]; rfl
  target := c.target
  atlas := IsometricPullback.chart_atlas e c.atlas

variable {f : BilinearField S N} {g : BilinearField S M}

theorem pull_array (he : inducedField S S e g = f) :
    EqOn ((c.pull e).array f) (c.array g) (exterior 1) := by
  intro x hx
  have ht : x ∈ c.chart.target := c.target.symm ▸ hx
  have h := IsometricPullback.coefficients e he c.atlas ht
  change WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
    Atlas.coefficients (IsometricPullback.chart e c.chart) f x
      (Initial.basis ij.1) (Initial.basis ij.2)) = _
  rw [h]
  rfl

theorem pull_metricArray (he : inducedField S S e g = f) :
    EqOn ((c.pull e).metricArray f) (c.metricArray g) (exterior 1) := by
  intro x hx
  rw [metricArray,metricArray,c.pull_array e he hx]

end Curvature.EndChart
