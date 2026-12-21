import Curvature.Geometry.Temporal.FlatChart
import Curvature.Measure.ChartDensity.Induced
import Curvature.Geometry.ClockTransport

/-!
# A time cut and the required atlas properties

The carrier in `st:finite-P1:cauchy-restriction` is the full subtype
over the smaller time domain, with the subspace topology. The forward
extension below represents cut coordinates in ambient coordinates on
the retained side. No local inverse into the subtype is required off it.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut

abbrev Cut {M : Type*} (t : M → ℝ) (K : Time.Domain) := ↥(t ⁻¹' K.carrier)

abbrev Model := EuclideanSpace ℝ (Fin 4)

abbrev Half := EuclideanHalfSpace 4

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

structure Structure (I : ModelWithCorners ℝ E H) (t : M → ℝ) (K : Time.Domain) where
  charts : ChartedSpace Half (Cut t K)
  manifold : letI := charts
             IsManifold (𝓡∂ 4) ∞ (Cut t K)
  atlas : letI := charts
          HasChartExtensions (𝓡∂ 4) (𝓡∂ 4) (id : Cut t K → Cut t K)
  extensions : letI := charts
               HasChartExtensions (𝓡∂ 4) I (Subtype.val : Cut t K → M)
  forward : letI := charts
            ∀ (p a : Cut t K) (b : M), p ∈ (extChartAt (𝓡∂ 4) a).source →
              p.val ∈ (extChartAt I b).source →
              ∃ (f : E → Model) (U : Set E), IsOpen U ∧ extChartAt I b p.val ∈ U ∧
                ContDiffOn ℝ ∞ f U ∧ ∀ z : Cut t K, z.val ∈ (extChartAt I b).source →
                  extChartAt I b z.val ∈ U → z ∈ (extChartAt (𝓡∂ 4) a).source ∧
                    f (extChartAt I b z.val) = extChartAt (𝓡∂ 4) a z
  smooth : letI := charts
           ContMDiff (𝓡∂ 4) I ∞ (Subtype.val : Cut t K → M)
  invertible : letI := charts
               ∀ p : Cut t K, (mfderiv (𝓡∂ 4) I Subtype.val p).IsInvertible
  boundary : letI := charts
             ∀ p : Cut t K, (𝓡∂ 4).IsBoundaryPoint p ↔ t p.val ∈ K.ends

end Curvature.TimeCut
