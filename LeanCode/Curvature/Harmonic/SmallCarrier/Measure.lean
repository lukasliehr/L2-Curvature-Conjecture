import Curvature.Harmonic.SmallCarrier.Basic
import Curvature.Harmonic.SmallCarrier.Measure.Ricci
import Curvature.Measure.Divergence.Integral

/-!
# Transport of Riemannian volume and the Ricci norm

Step 1 of `sc:harmonic:radius-theorem`. Compare the densities in
corresponding charts of the two carriers. The resulting equality is
an equality of measures, hence applies to all restrictions, with no
finiteness requirement on either side.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace Module
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.SmallCarrier

local notation "I" => 𝓘(ℝ, X)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold I ∞ N]
    (e : Diffeomorph I I N M ∞) {g : BilinearField I M} (hg : IsRiemannian I g)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

theorem volume_comap :
    volumeMeasure (riemannian e hg) = (volumeMeasure hg).comap e := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  apply measure_ext_of_open_cover (fun x : N => (chart e (chartAt X (e x))).open_source)
  · refine iUnion_eq_univ_iff.mpr fun x => ⟨x,?_⟩
    rw [chart_source]
    exact mem_chart_source X (e x)
  intro x A hA hs
  let χ := chartAt X (e x)
  have ht : e '' A ⊆ χ.source := by
    rw [chart_source] at hs
    exact image_subset_iff.mpr hs
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas (e x)
  have hξ := chart_atlas e hχ
  rw [volumeMeasure, (riemannian e hg).volumeMeasure_chart _
    (MetricCoordinates.fromAtlas hξ) hA hs]
  erw [hm.comap_apply, volumeMeasure,
    hg.volumeMeasure_chart _ (MetricCoordinates.fromAtlas hχ) (hm.measurableSet_image' hA) ht]
  change (∫⁻ y in (chart e χ) '' A, ENNReal.ofReal
    ((MetricCoordinates.fromAtlas hξ).density b (pull e g) y)) =
    ∫⁻ y in χ '' (e '' A), ENNReal.ofReal ((MetricCoordinates.fromAtlas hχ).density b g y)
  rw [Set.image_image]
  have hi : (chart e χ '' A) ⊆ (chart e χ).target :=
    (Set.image_mono hs).trans (chart e χ).image_source_eq_target.subset
  apply lintegral_congr_ae
  filter_upwards [(ae_restrict_mem (chart e χ).open_target.measurableSet).filter_mono
    (ae_mono (Measure.restrict_mono_set _ hi))] with y hy
  have hy' : y ∈ χ.target := (chart_target e χ) ▸ hy
  unfold MetricCoordinates.density
  rw [MetricCoordinates.fromAtlas_form hξ _ hy,MetricCoordinates.fromAtlas_form hχ _ hy',
    coefficients e g hχ hy']

theorem volume_image (A : Set N) :
    volumeMeasure (riemannian e hg) A = volumeMeasure hg (e '' A) := by
  rw [volume_comap e hg]
  exact (show MeasurableEmbedding e from e.toHomeomorph.measurableEmbedding).comap_apply _ _

theorem volume_pushforward (A : Set N) :
    ((volumeMeasure (riemannian e hg)).restrict A).map e =
      (volumeMeasure hg).restrict (e '' A) := by
  have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  ext W hW
  rw [Measure.map_apply hm.measurable hW,Measure.restrict_apply (hm.measurable hW),
    volume_image,Measure.restrict_apply hW,image_preimage_inter]

theorem ricciSize_image (A : Set N) :
    ricciSize (riemannian e hg) A = ricciSize hg (e '' A) := by
  have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [ricciSize,ricciSize,← volume_pushforward e hg,hm.eLpNorm_map_measure]
  exact eLpNorm_congr_ae (.of_forall fun x =>
    ricci_norm_map e hg (riemannian e hg) (fun _ _ _ => rfl) x)

end Curvature.Harmonic.SmallCarrier
