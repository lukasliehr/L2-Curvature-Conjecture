import Curvature.Harmonic.ComponentDistance
import Curvature.Measure.Divergence.Integral

/-!
# Volume on an open submanifold

For `st:x3-019:component` use the preferred charts to compare Borel
measures. The image of each patch and its density are unchanged by
inclusion, without any finiteness hypothesis on the full set.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic
open Atlas
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (U : Opens M)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem restricted_volume :
    volumeMeasure (restrict_riemannian hg U) = (volumeMeasure hg).comap (Subtype.val : U → M) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  apply measure_ext_of_open_cover (fun p : U => (chartAt X p).open_source)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x,mem_chart_source X x⟩)
  intro p A hA hs
  have hm : MeasurableEmbedding (Subtype.val : U → M) := MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  have hc : ∀ z ∈ (chartAt X p).source, z.val ∈ (chartAt X p.val).source := by
    intro z hz
    rw [Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_source] at hz
    exact hz
  have ht : Subtype.val '' A ⊆ (chartAt X p.val).source := by
    rintro _ ⟨z,hz,rfl⟩
    exact hc z (hs hz)
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hξ := chart_mem_maximalAtlas («I» := I) (n := ∞) p.val
  rw [volumeMeasure, (restrict_riemannian hg U).volumeMeasure_chart _
    (MetricCoordinates.fromAtlas hχ) hA hs]
  erw [hm.comap_apply, volumeMeasure,
    hg.volumeMeasure_chart _ (MetricCoordinates.fromAtlas hξ) (hm.measurableSet_image' hA) ht]
  change (∫⁻ y in (chartAt X p) '' A, ENNReal.ofReal
    ((MetricCoordinates.fromAtlas hχ).density b (restrictMetric U g) y)) =
    ∫⁻ y in (chartAt X p.val) '' (Subtype.val '' A), ENNReal.ofReal
      ((MetricCoordinates.fromAtlas hξ).density b g y)
  rw [Set.image_image]
  have hi : (chartAt X p '' A) ⊆ (chartAt X p).target :=
    (Set.image_mono hs).trans (chartAt X p).image_source_eq_target.subset
  apply lintegral_congr_ae
  filter_upwards [(ae_restrict_mem (chartAt X p).open_target.measurableSet).filter_mono
    (ae_mono (Measure.restrict_mono_set _ hi))] with y hy
  obtain ⟨z,h₁,rfl⟩ := (chartAt X p).surjOn hy
  have h₂ := hc z h₁
  have he := inclusion_coefficients (g := g) U hχ h₁ hξ h₂ (fun _ _ => rfl)
  unfold MetricCoordinates.density
  rw [MetricCoordinates.fromAtlas_form hχ _ ((chartAt X p).map_source h₁),he]
  change _ = ENNReal.ofReal (metricDensity b ((MetricCoordinates.fromAtlas hξ).form g
    (chartAt X p.val z.val)))
  rw [MetricCoordinates.fromAtlas_form hξ _ ((chartAt X p.val).map_source h₂)]

theorem volume_image (A : Set U) :
    volumeMeasure (restrict_riemannian hg U) A = volumeMeasure hg (Subtype.val '' A) := by
  rw [restricted_volume hg U]
  exact (MeasurableEmbedding.subtype_coe U.isOpen.measurableSet).comap_apply _ _

end Curvature.Harmonic
