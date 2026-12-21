import Curvature.Measure.Coarea.FoliationChart.Volume

/-!
# Completed chart measures on arbitrary subsets

`st:fd006-1:chart-volume`. Both chart maps preserve the null sets
on their respective domains. Thus the image of a completed measurable
set is completed measurable, and weighted volume agrees even at the
level of the two outer measures.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea

private theorem nullMeasurable_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {f : X → Y} {A : Set Y} (hf : AEMeasurable f μ)
    (hA : NullMeasurableSet A (μ.map f)) : NullMeasurableSet (f ⁻¹' A) μ := by
  obtain ⟨B,hB,he⟩ := hA
  exact (hf.nullMeasurable hB).congr (he.symm.comp_tendsto (Measure.tendsto_ae_map hf))

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} {χ : OpenPartialHomeomorph M E}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (hg : IsRiemannian 𝓘(ℝ,E) g) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {A : Set M}

include hχ in
theorem completed_image_iff (hs : A ⊆ χ.source) :
    NullMeasurableSet A (hg.volumeMeasure b) ↔ NullMeasurableSet (χ '' A) volume := by
  constructor
  · intro h
    have ha := h.mono_ac (Measure.absolutelyContinuous_restrict (s := χ.source))
    rw [← map_chart_symm b hg hχ] at ha
    have hi := nullMeasurable_preimage (chart_symm_aemeasurable b hg hχ) ha
    have he := (completed_coordinates_iff b hg hχ _).mp hi
    rw [nullMeasurableSet_restrict χ.open_target.measurableSet.nullMeasurableSet,inter_comm,
      ← χ.image_eq_target_inter_inv_preimage hs] at he
    exact he
  · intro h
    have ha := h.mono_ac (Measure.absolutelyContinuous_restrict (s := χ.target))
    have hb := (completed_coordinates_iff b hg hχ _).mpr ha
    rw [← map_chart_volume b hg hχ] at hb
    have he := nullMeasurable_preimage
      (χ.continuousOn.aemeasurable χ.open_source.measurableSet) hb
    have hi : χ ⁻¹' (χ '' A) ∩ χ.source = A := by
      exact Set.ext fun x => ⟨by
        rintro ⟨⟨y,hy,hyx⟩,hx⟩
        exact χ.injOn (hs hy) hx hyx ▸ hy,fun hx => ⟨mem_image_of_mem χ hx,hs hx⟩⟩
    rwa [nullMeasurableSet_restrict χ.open_source.measurableSet.nullMeasurableSet,hi] at he

theorem completed_chart_volume (hs : A ⊆ χ.source) :
    hg.spatialVolume b A = (weightedVolume b hχ g).completion (χ '' A) := by
  rw [hg.spatialVolume_apply,Measure.completion_apply]
  apply le_antisymm
  · rw [← map_chart_volume b hg hχ]
    exact (Measure.restrict_eq_self _ hs).symm.le.trans (Measure.le_map_apply_image
      (χ.continuousOn.aemeasurable χ.open_source.measurableSet) A)
  · have h := Measure.le_map_apply_image (chart_symm_aemeasurable b hg hχ) (χ '' A)
    rwa [map_chart_symm b hg hχ,(χ.leftInvOn.mono hs).image_image,Measure.restrict_eq_self _ hs] at h

end Curvature.Coarea
