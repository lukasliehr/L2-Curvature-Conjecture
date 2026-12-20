import Curvature.Geometry.Bracket
import Curvature.Geometry.Connection
import Curvature.Tensor.MetricField

/-!
# The metric connection in any compatible chart

For boundaryless models, the coordinate formula for the ambient derivative
agrees with the usual derivative of the components in every maximal-atlas chart.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ ξ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M}
    {Y : ∀ p : M, TangentSpace 𝓘(ℝ, E) p}

local notation "I" => 𝓘(ℝ, E)

namespace Atlas

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
/-- Smoothness of the transition on the overlap in the first model. -/
theorem smooth_change (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (ξ ∘ χ.symm) (χ.target ∩ χ.symm ⁻¹' ξ.source) := by
  apply (χ.isOpen_inter_preimage_symm ξ.open_source).contDiffOn_iff.mpr
  intro z hz
  exact contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas hξ hz.2).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas hχ hz.1))

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
theorem vectorCoords_transition (hχ : χ ∈ maximalAtlas I ∞ M)
    (hξ : ξ ∈ maximalAtlas I ∞ M) (Y : ∀ p : M, TangentSpace I p)
    {z : E} (hz : z ∈ χ.target ∩ χ.symm ⁻¹' ξ.source) :
    fderiv ℝ (ξ ∘ χ.symm) z (vectorCoords χ Y z) = vectorCoords ξ Y ((ξ ∘ χ.symm) z) := by
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hz.1
  have hp' : p ∈ ξ.source := by
    have H : χ.symm (χ p) ∈ ξ.source := hz.2
    rwa [χ.left_inv hp] at H
  rw [Function.comp_apply, χ.left_inv hp, vectorCoords_apply hχ hp, vectorCoords_apply hξ hp',
    transition_apply hχ hp hξ hp', ContinuousLinearEquiv.symm_apply_apply]

end Atlas

namespace SmoothMetric

theorem chart_pullback (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hξ : ξ ∈ maximalAtlas I ∞ M) :
    MetricPullbackOn (ξ ∘ χ.symm) (coefficients χ g) (coefficients ξ g)
      (χ.target ∩ χ.symm ⁻¹' ξ.source) (χ.target ∩ χ.symm ⁻¹' ξ.source) ξ.target := by
  have ho := χ.isOpen_inter_preimage_symm ξ.open_source
  refine ⟨(hg.chart_metric hχ).mono ho inter_subset_left, hg.chart_metric hξ,
    smooth_change hχ hξ, ho.uniqueDiffOn, Subset.rfl, fun _ hz => ξ.map_source hz.2, rfl, ?_⟩
  intro z hz u v
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hz.1
  have hp' : p ∈ ξ.source := by
    have H : χ.symm (χ p) ∈ ξ.source := hz.2
    rwa [χ.left_inv hp] at H
  rw [Function.comp_apply, χ.left_inv hp]
  exact coefficients_transition hχ hp hξ hp' g u v

private theorem vectorDerivative_preferred (hg : SmoothMetric I g) (p : M)
    (Y : ∀ p : M, TangentSpace I p) (u : TangentSpace I p) :
    chartD I p p (hg.vectorDerivative Y p u) =
      fderiv ℝ (vectorCoords (chartAt E p) Y) (chartAt E p p) (chartD I p p u) +
        christoffel (coefficients (chartAt E p) g) (chartAt E p p) (chartD I p p u)
          (chartD I p p (Y p)) := by
  obtain ⟨U, A⟩ := hg.representative_spec p
  have hp := mem_extChartAt_source («I» := I) p
  have ht := mem_extChartAt_target («I» := I) p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have he : vectorEntry I p Y =ᶠ[𝓝 (extChartAt I p p)] vectorCoords (chartAt E p) Y := by
    filter_upwards [(isOpen_extChartAt_target («I» := I) p).mem_nhds ht] with z hz
    obtain ⟨r, hr, rfl⟩ := (extChartAt I p).surjOn hz
    rw [vectorEntry_apply hr]
    exact (vectorCoords_apply hχ (by rwa [← extChartAt_source I] : r ∈ (chartAt E p).source) Y).symm
  let L := (extChartAt I p).target ∩ U
  have hL : L ⊆ (chartAt E p).target := by
    intro z hz
    have H := hz.1
    rw [extChartAt_target] at H
    exact H.1
  have hG : EqOn (hg.representative p) (coefficients (chartAt E p) g) L :=
    fun z hz => (A.agrees hz).trans (chartMetric_eq_coefficients g p (hL hz))
  have hΓ := A.metric.christoffel_eqOn (hg.chart_metric hχ)
    ((uniqueDiffOn_extChartAt_target p).inter A.metric.isOpen) inter_subset_right hL hG
  unfold vectorDerivative vectorDerivativeInChart
  simp only [ContinuousLinearMap.comp_apply, (chartD_invertible I hp).self_apply_inverse]
  rw [fderivWithin_of_isOpen (isOpen_extChartAt_target p) ht, he.fderiv_eq (𝕜 := ℝ),
    hΓ (show extChartAt I p p ∈ L from ⟨ht, A.mem⟩)]
  rfl

/-- `sc:geometry:covariant-vector` for the actual manifold derivative on an
arbitrary local field differentiable at this point. -/
theorem vectorDerivative_inChart (hg : SmoothMetric I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hY : MDifferentiableAt I (I).tangent (T% Y) p) (u : TangentSpace I p) :
    differential hχ hp (hg.vectorDerivative Y p u) =
      fderiv ℝ (vectorCoords χ Y) (χ p) (differential hχ hp u) +
        christoffel (coefficients χ g) (χ p) (differential hχ hp u)
          (differential hχ hp (Y p)) := by
  let ξ := chartAt E p
  have hξ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hξp := mem_chart_source E p
  have hP := hg.chart_pullback hξ hχ
  have hx : ξ p ∈ ξ.target ∩ ξ.symm ⁻¹' χ.source := by
    refine ⟨ξ.map_source hξp, ?_⟩
    change ξ.symm (ξ p) ∈ χ.source
    rwa [ξ.left_inv hξp]
  have h₁ := differentiableAt_vectorCoords hξ hξp hY
  have h₂ : DifferentiableAt ℝ (vectorCoords χ Y) ((χ ∘ ξ.symm) (ξ p)) := by
    rw [Function.comp_apply, ξ.left_inv hξp]
    exact differentiableAt_vectorCoords hχ hp hY
  have H := hP.direction_map (fun _ hz => vectorCoords_transition hξ hχ Y hz) hx h₁ h₂
    (differential hξ hξp u)
  have he := hg.vectorDerivative_preferred p Y u
  change differential hξ hξp (hg.vectorDerivative Y p u) =
    fderiv ℝ (vectorCoords ξ Y) (ξ p) (differential hξ hξp u) +
      christoffel (coefficients ξ g) (ξ p) (differential hξ hξp u)
        (differential hξ hξp (Y p)) at he
  dsimp only [ξ] at H he
  rw [vectorCoords_apply hξ hξp, ← he, transition_apply hξ hξp hχ hp,
    transition_apply hξ hξp hχ hp, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply,
    (chartAt E p).left_inv hξp, vectorCoords_apply hχ hp] at H
  exact H

end SmoothMetric

end Curvature
