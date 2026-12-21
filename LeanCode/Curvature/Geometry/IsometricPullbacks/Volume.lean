import Curvature.Geometry.IsometricPullbacks.Distance
import Curvature.Introduction.VolumeRadius
import Curvature.Measure.Divergence.Integral

/-!
# Borel volume and the volume radius

For `st:fm208-1:isometric-pullbacks`, compare the two chart densities
on the entire common Euclidean target. This identifies the pushforward
on every Borel set. The equality for restricted measures also holds on
arbitrary subsets by the measurable embedding property.
-/

open Filter Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsometricPullback

variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M N ∞) {r s : ℕ}
local notation "I" => 𝓘(ℝ,E)
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,E) ∞ N]
    {g : BilinearField 𝓘(ℝ,E) M} {h : BilinearField 𝓘(ℝ,E) N}
    (hg : IsRiemannian 𝓘(ℝ,E) g) (hh : IsRiemannian 𝓘(ℝ,E) h)
    (he : inducedField 𝓘(ℝ,E) 𝓘(ℝ,E) e h = g)
open MeasureTheory

section Volume
variable [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis ι ℝ E)

include he

theorem volume_comap : hg.volumeMeasure b = (hh.volumeMeasure b).comap e := by
  have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  apply measure_ext_of_open_cover (fun x : M => (chart e (chartAt E (e x))).open_source)
  · refine iUnion_eq_univ_iff.mpr fun x => ⟨x,?_⟩
    rw [chart_source]
    exact mem_chart_source E (e x)
  intro x A hA hs
  let χ := chartAt E (e x)
  have ht : e '' A ⊆ χ.source := image_subset_iff.mpr hs
  have hχ : χ ∈ maximalAtlas I ∞ N := chart_mem_maximalAtlas (e x)
  have hξ := chart_atlas e hχ
  rw [hg.volumeMeasure_chart _ (MetricCoordinates.fromAtlas hξ) hA hs]
  erw [hm.comap_apply,
    hh.volumeMeasure_chart _ (MetricCoordinates.fromAtlas hχ) (hm.measurableSet_image' hA) ht]
  change (∫⁻ y in (chart e χ) '' A, ENNReal.ofReal
    ((MetricCoordinates.fromAtlas hξ).density b g y)) =
    ∫⁻ y in χ '' (e '' A), ENNReal.ofReal ((MetricCoordinates.fromAtlas hχ).density b h y)
  rw [Set.image_image]
  have hi : (chart e χ '' A) ⊆ (chart e χ).target :=
    (Set.image_mono hs).trans (chart e χ).image_source_eq_target.subset
  apply lintegral_congr_ae
  filter_upwards [(ae_restrict_mem (chart e χ).open_target.measurableSet).filter_mono
    (ae_mono (Measure.restrict_mono_set _ hi))] with y hy
  have hy' : y ∈ χ.target := (chart_target e χ) ▸ hy
  unfold MetricCoordinates.density
  rw [MetricCoordinates.fromAtlas_form hξ _ hy,MetricCoordinates.fromAtlas_form hχ _ hy',
    coefficients e he hχ hy']

theorem volume_image (A : Set M) : hg.volumeMeasure b A = hh.volumeMeasure b (e '' A) := by
  rw [volume_comap e hg hh he]
  exact (show MeasurableEmbedding e from e.toHomeomorph.measurableEmbedding).comap_apply _ _

theorem volume_restrict (A : Set M) :
    ((hg.volumeMeasure b).restrict A).map e = (hh.volumeMeasure b).restrict (e '' A) := by
  have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  ext W hW
  rw [Measure.map_apply hm.measurable hW,Measure.restrict_apply (hm.measurable hW),
    volume_image e hg hh he,Measure.restrict_apply hW,image_preimage_inter]

theorem volume_pushforward :
    (hg.volumeMeasure b).map e = hh.volumeMeasure b := by
  have hr : Set.range e = Set.univ := (show Function.Surjective e from e.surjective).range_eq
  simpa only [Measure.restrict_univ,image_univ,hr] using
    volume_restrict e hg hh he b univ

theorem volume_basis (c : OrthonormalBasis κ ℝ E) :
    (hg.volumeMeasure b).map e = hh.volumeMeasure c := by
  rw [volume_pushforward e hg hh he,hh.volumeMeasure_basis b c]

theorem measure_preserving : MeasurePreserving e (hg.volumeMeasure b) (hh.volumeMeasure b) :=
  ⟨e.continuous.measurable,volume_pushforward e hg hh he b⟩

theorem lintegral (f : N → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (e x) ∂hg.volumeMeasure b) = ∫⁻ y, f y ∂hh.volumeMeasure b := by
  rw [← volume_pushforward e hg hh he b,lintegral_map hf e.continuous.measurable]

theorem eLpNorm_image {F : Type*} [NormedAddCommGroup F] (A : Set M)
    (f : N → F) (p : ℝ≥0∞) :
    eLpNorm (f ∘ e) p ((hg.volumeMeasure b).restrict A) =
      eLpNorm f p ((hh.volumeMeasure b).restrict (e '' A)) := by
  have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← volume_restrict e hg hh he b,hm.eLpNorm_map_measure]

theorem tensor_eLpNorm (A : Set M) (F : Tensor.Field E N r s) (p : ℝ≥0∞) :
    eLpNorm (fun x => hg.tensorNorm (pull e F x)) p ((hg.volumeMeasure b).restrict A) =
      eLpNorm (fun y => hh.tensorNorm (F y)) p ((hh.volumeMeasure b).restrict (e '' A)) := by
  simp_rw [tensorNorm e hg hh he]
  exact eLpNorm_image e hg hh he b A (fun y => hh.tensorNorm (F y)) p

theorem volume_ball (x : M) (r : ℝ) :
    hg.volumeMeasure b (hg.spatialBall x r) = hh.volumeMeasure b (hh.spatialBall (e x) r) := by
  rw [volume_image e hg hh he,ball_image e hg hh he]

end Volume

section Radius
open Harmonic (X)

variable {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']
    [ChartedSpace X L] [ChartedSpace X L']
    [IsManifold 𝓘(ℝ,X) ∞ L] [IsManifold 𝓘(ℝ,X) ∞ L']
    [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
    [MeasurableSpace L'] [BorelSpace L'] [SecondCountableTopology L']
    {k : BilinearField 𝓘(ℝ,X) L} {k' : BilinearField 𝓘(ℝ,X) L'}

theorem volumeRadius_eq (Φ : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) L L' ∞)
    (hk : IsRiemannian 𝓘(ℝ,X) k) (hk' : IsRiemannian 𝓘(ℝ,X) k')
    (hΦ : inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) Φ k' = k) (r : ℝ) :
    volumeRadius hk r = volumeRadius hk' r := by
  unfold volumeRadius Harmonic.volumeMeasure
  simp_rw [volume_ball Φ hk hk' hΦ]
  exact Equiv.iInf_comp (g := fun y => ⨅ ρ : Ioc (0:ℝ) r,
    Harmonic.volumeMeasure hk' (hk'.spatialBall y ρ.val) / ENNReal.ofReal (ρ.val ^ 3)) Φ.toEquiv

end Radius
end Curvature.IsometricPullback
