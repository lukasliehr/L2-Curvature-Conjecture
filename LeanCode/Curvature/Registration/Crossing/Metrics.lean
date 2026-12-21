import Curvature.Registration.Crossing.Metrics.Physical
import Curvature.Registration.Crossing.Metrics.Jet

/-!
# Common gauge data at the crossing cap

Step 3 of `sc:registration:crossing-cap`. Both smooth nondegenerate
metrics are vacuum on the entire open common domain. Only the cap
values and first jets are asserted equal here.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing

open Einstein (X metric spacetime jet regular)
open Sobolev (axis)
open Temporal (Model)

local notation "A" => 𝓘(ℝ,Model)
local notation "P" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {t : M → ℝ} {Y : M → X} {G : X → Chart.Form X} {V U₁ : Set X}
    {b T : ℝ} {R : ℝ → ℝ} {ψ : Model → M} {ψb : Harmonic.X → M}
    {W : Set M} {e : OpenPartialHomeomorph M Model} {y : X}

theorem both_metrics [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (h : CommonInverse I t Y U₁ b T R ψ ψb W e)
    (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M)) (hVac : hg.Vacuum)
    (hG : Chart.IsMetricOn G V) (hV : U₁ ⊆ V)
    (hVacG : ∀ y ∈ V, y 0 < 0 → Chart.ricci G y = 0)
    (hR : Continuous R) (hmono : StrictMono R)
    (hi : ∀ z ∈ graphDomain b T R, ∀ v w, g (ψ z) v w =
      G (Y (ψ z)) (mvfderiv I Y (ψ z) v) (mvfderiv I Y (ψ z) w)) :
    MetricData (O e) (g₁ I g e) ∧ MetricData (O e) (g₂ Y G e) ∧
    EqOn (g₁ I g e) (g₂ Y G e) (Gauge.cap b (R b)) ∧
    EqOn (jet (g₁ I g e)) (jet (g₂ Y G e)) (Gauge.cap b (R b)) := by
  have h₁ := physical_data h hg ha hVac
  have h₂ := reference_data h hG hV hVacG
  exact ⟨h₁,h₂,metrics_cap h hg hG hV hR hmono hi h₁ h₂⟩

end Curvature.Registration.Crossing
