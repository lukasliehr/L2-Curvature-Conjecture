import Curvature.Harmonic.RestrictedRicci
import Curvature.Harmonic.Change

/-!
# Comparing charts before and after inclusion

For `st:x3-019:component` take a chart on the open submanifold and
the chart with the same values and source on the ambient manifold.
Their coordinate equations agree on the entire common image.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic
open Atlas
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (U : Opens M)

structure ChartPair (χ : OpenPartialHomeomorph U X) (ξ : OpenPartialHomeomorph M X) : Prop where
  local_atlas : χ ∈ maximalAtlas I ∞ U
  atlas : ξ ∈ maximalAtlas I ∞ M
  source : Subtype.val '' χ.source = ξ.source
  apply : ∀ z : U, χ z = ξ z.val

namespace ChartPair
variable {U} {χ : OpenPartialHomeomorph U X} {ξ : OpenPartialHomeomorph M X} (h : ChartPair U χ ξ)
include h

omit [IsManifold I ∞ M] in
theorem mem {x : U} (hx : x ∈ χ.source) : x.val ∈ ξ.source :=
  h.source ▸ Set.mem_image_of_mem Subtype.val hx

omit [IsManifold I ∞ M] in
theorem target : χ.target = ξ.target := by
  rw [← χ.image_source_eq_target,← ξ.image_source_eq_target,← h.source,image_image]
  exact congrArg (fun f => f '' χ.source) (funext h.apply)

theorem forms : EqOn (coefficients χ (restrictMetric U g)) (coefficients ξ g) χ.target := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  exact (inclusion_coefficients U h.local_atlas hx h.atlas (h.mem hx)
    (fun z _ => h.apply z)).trans (congrArg (coefficients ξ g) (h.apply x).symm)

theorem matrices {y : X} (hy : y ∈ χ.target) :
    metricMatrix χ (restrictMetric U g) =ᶠ[𝓝 y] metricMatrix ξ g := by
  filter_upwards [χ.open_target.mem_nhds hy] with z hz
  rw [metricMatrix,metricMatrix,h.forms hz]

theorem hessian :
    hessianNorm χ (restrictMetric U g) = hessianNorm ξ g := by
  rw [hessianNorm,hessianNorm,← h.target]
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
  have he (i j a b : Fin 3) :
      Sobolev.directional [Sobolev.axis a,Sobolev.axis b]
        (fun z => metricMatrix χ (restrictMetric U g) z i j) y =
      Sobolev.directional [Sobolev.axis a,Sobolev.axis b]
        (fun z => metricMatrix ξ g z i j) y := by
    refine (Sobolev.directional_congr ?_ _).eq_of_nhds
    filter_upwards [h.matrices (g:=g) hy] with z hz using by rw [hz]
  simp only [hessianSize,he]

theorem coordinate {x : U} (hx : x ∈ χ.source) (i : Fin 3) :
    laplacian (restrict_riemannian hg U) (fun z => χ z i) x =
      laplacian hg (fun z => ξ z i) x.val := by
  have hy := χ.map_source hx
  have hc : ((fun z => χ z i) ∘ χ.symm) =ᶠ[𝓝 (χ x)] ((fun z => ξ z i) ∘ ξ.symm) := by
    filter_upwards [χ.open_target.mem_nhds hy] with y hh
    simp only [Function.comp_apply,χ.right_inv hh, ξ.right_inv (h.target ▸ hh)]
  rw [← laplace_chart (restrict_riemannian hg U) h.local_atlas hx χ.open_source
        (coordinate_smooth h.local_atlas i) hx,
      ← laplace_chart hg h.atlas (h.mem hx) ξ.open_source (coordinate_smooth h.atlas i) (h.mem hx),
      ← h.apply x,laplace_local hc]
  have hm := h.matrices (g:=g) hy
  unfold RicciCoordinates.laplace
  rw [show RicciCoordinates.density (metricMatrix χ (restrictMetric U g)) (χ x) =
    RicciCoordinates.density (metricMatrix ξ g) (χ x) by
      rw [RicciCoordinates.density,RicciCoordinates.density,hm.eq_of_nhds]]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a _ => ?_)
  unfold RicciCoordinates.part
  refine congrArg (fun L : X →L[ℝ] ℝ => L _) (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [hm] with z hz
  simp only [RicciCoordinates.flux,RicciCoordinates.density,hz]

end ChartPair
end Curvature.Harmonic
