import Curvature.Geometry.AtlasConnection
import Curvature.Geometry.CurvatureTransport
import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Measure.ChartDensity.Induced

/-!
# Ambient curvature components in a maximal chart

For `st:a15-induced:persistence`, every derivative slot is an
ambient slot. Transport all of them before restricting to a leaf.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Graph.Intrinsic
open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M}

theorem jet_chart (hg : SmoothMetric 𝓘(ℝ,E) g) {c : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {p : M} (hp : p ∈ c.source)
    (j : ℕ) (u : Fin (4+j) → TangentSpace 𝓘(ℝ,E) p) :
    hg.jet j p u = Chart.curvatureJet (coefficients c g) j (c p) (fun i => differential hc hp (u i)) := by
  let e := chartAt E p
  have he := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) p
  have h₀ : p ∈ e.source := mem_chart_source E p
  have hm : MetricRepresentative 𝓘(ℝ,E) g p p (coefficients e g) e.target := by
    refine ⟨mem_extChartAt_source p,e.map_source h₀,hg.chart_metric he,?_⟩
    exact fun _ hx => (chartMetric_eq_coefficients g p hx.2).symm
  have hw : e p ∈ e.target ∩ e.symm ⁻¹' c.source :=
    ⟨e.map_source h₀,show e.symm (e p) ∈ c.source by rwa [e.left_inv h₀]⟩
  have P := hg.chart_pullback he hc
  have h := P.curvatureJet_map j hw (fun i => differential he h₀ (u i))
  simp only [e,Function.comp_apply,(chartAt E p).left_inv h₀,transition_apply he h₀ hc hp,
    ContinuousLinearEquiv.symm_apply_apply] at h
  rw [hg.jet_eq (chartExtensions_of_smooth contMDiff_id) hm]
  exact h

end Curvature.Graph.Intrinsic
