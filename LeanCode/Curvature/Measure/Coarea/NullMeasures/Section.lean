import Curvature.Measure.Coarea.NullMeasures.Volume

/-!
# Integrating the area of an individual section

For sc:coarea:null-measures a section measure is the pushforward
of the induced area on the section subtype. The chart formula is
valid for every real time, with an empty domain giving zero.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {f : M → ℝ≥0∞}

namespace NullSetting

open Classical in
def sectionMeasure (r s : ℝ) : Measure M :=
  if hr : r ∈ J.carrier then
    (h.area ⟨r,hr⟩ s).map (h.sectionInclusion ⟨r,hr⟩ s) else 0

omit [BorelSpace M] in
theorem section_outside {r : ℝ} (hr : r ∉ J.carrier) (s : ℝ) : h.sectionMeasure r s = 0 := by
  rw [sectionMeasure,dif_neg hr]

omit [BorelSpace M] in
theorem sectionMeasure_eq (r : J) (s : ℝ) :
    h.sectionMeasure r.val s = (h.area r s).map (h.sectionInclusion r s) := by
  rw [sectionMeasure,dif_pos r.property]

theorem lintegral_section (r : J) (s : ℝ) (hf : Measurable f) :
    (∫⁻ p, f p ∂h.sectionMeasure r.val s) =
      ∫⁻ x, f (h.sectionInclusion r s x) ∂h.area r s := by
  rw [h.sectionMeasure_eq,lintegral_map hf (h.section_embedding r s).continuous.measurable]

end NullSetting

namespace SpacetimeChart

variable {D : E ≃L[ℝ] (ℝ × ℝ) × Plane} (X : SpacetimeChart I J t u D)

def areaSource (r s : ℝ) : Set Plane := (fun y => D.symm ((r,s),y)) ⁻¹' X.source

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
theorem area_measurable (r s : ℝ) : MeasurableSet (X.areaSource r s) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  exact X.metricCoordinates.source_measurable.preimage
    (D.symm.continuous.comp (continuous_const.prodMk continuous_id)).measurable

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
theorem areaSource_mem {r s : ℝ} {y : Plane} (hy : y ∈ X.areaSource r s) :
    t (X.toFun (D.symm ((r,s),y))) = r ∧ u (X.toFun (D.symm ((r,s),y))) = s := by
  rw [X.time _ hy, X.label _ hy]
  change (D (D.symm ((r,s),y))).1.1 = r ∧ (D (D.symm ((r,s),y))).1.2 = s
  rw [D.apply_symm_apply]
  exact ⟨rfl,rfl⟩

variable (r : J) (s : ℝ) (Q : V ≃L[ℝ] ℝ × Plane)

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] in
theorem section_coordinate (x : h.sectionDomain r s)
    (hx : h.sectionInclusion r s x ∈ X.target) :
    D.symm ((r.val,s),(D (X.invFun (h.sectionInclusion r s x))).2) ∈ X.source := by
  have he : D.symm ((r.val,s),(D (X.invFun (h.sectionInclusion r s x))).2) =
      X.invFun (h.sectionInclusion r s x) := by
    apply D.injective
    rw [D.apply_symm_apply]
    exact Prod.ext (Prod.ext ((X.inv_time hx).trans (h.toTemporalSlab.level _ x.val)).symm
      ((X.inv_label hx).trans x.property.2).symm) rfl
  rw [he]
  exact X.map_target' hx

theorem lintegral_area (hf : Measurable f) (hs : Function.support f ⊆ X.target)
    (x : h.sectionDomain r s) :
    (∫⁻ p, f p ∂h.sectionMeasure r.val s) =
      ∫⁻ y in X.areaSource r.val s, f (X.toFun (D.symm ((r.val,s),y))) *
        ENNReal.ofReal (X.Jarea g (D.symm ((r.val,s),y))) := by
  letI : Nonempty (P r) := ⟨x.val⟩
  letI := (h.embedded r s).charted
  letI := (h.embedded r s).manifold
  let C := ((X.slice h.split h r).slice s).coordinates x
  have hC := X.section_chart h.split h r s x
  let Y := MetricCoordinates.ofOpen C.symm
    ((contMDiffOn_symm_of_mem_maximalAtlas hC).of_le (by simp))
    ((contMDiffOn_of_mem_maximalAtlas hC).of_le (by simp))
  let H := h.section_metric r s
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hY : Y.source = X.areaSource r.val s := X.section_target h.split h r s
  have hsup : Function.support (f ∘ h.sectionInclusion r s) ⊆ Y.target := fun _ hz => hs hz
  have hm := hf.comp (h.section_embedding r s).continuous.measurable
  have hi := H.toSmoothMetric.lintegral_volumeMeasure b Y hm hsup
  rw [h.lintegral_section _ _ hf]
  refine hi.trans ?_
  rw [hY]
  refine setLIntegral_congr_fun (X.area_measurable _ _) fun y hy => ?_
  have hφ : Y.source ∈ 𝓝 y := C.open_target.mem_nhds (show y ∈ Y.source by rwa [hY])
  have he : Y.form (inducedField 𝓘(ℝ,Plane) I (h.sectionInclusion r s) g) y = X.areaForm g (D.symm ((r.val,s),y)) := by
    refine Eq.trans ?_ (X.section_form h.split h r s x hy)
    rw [MetricCoordinates.form,MetricCoordinates.paramD,mfderivWithin_of_mem_nhds hφ]
    rfl
  rw [Function.comp_apply, show h.sectionInclusion r s (Y.toFun y) = _ from
    X.section_apply h.split h r s x hy,MetricCoordinates.density,he,
    metricDensity_of_positive _ (fun _ _ => h.metric.symm _ _ _) (X.area_positive h hy)]
  rfl

theorem lintegral_section (hf : Measurable f) (hs : Function.support f ⊆ X.target)
    (r s : ℝ) :
    (∫⁻ p, f p ∂h.sectionMeasure r s) =
      ∫⁻ y in X.areaSource r s, f (X.toFun (D.symm ((r,s),y))) *
        ENNReal.ofReal (X.Jarea g (D.symm ((r,s),y))) := by
  by_cases hn : (X.areaSource r s).Nonempty
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨ht,hu⟩ := X.areaSource_mem hy
    let a : J := ⟨r,ht ▸ h.values _⟩
    have H : X.toFun (D.symm ((r,s),y)) ∈ h.sectionSet a.val s := ⟨ht,hu⟩
    rw [← h.section_range] at H
    obtain ⟨x,_⟩ := H
    exact X.lintegral_area h a s hf hs x
  · rw [not_nonempty_iff_eq_empty.mp hn,setLIntegral_empty]
    by_cases hr : r ∈ J.carrier
    · let a : J := ⟨r,hr⟩
      rw [h.lintegral_section a s hf]
      have he (x : h.sectionDomain a s) : f (h.sectionInclusion a s x) = 0 := by
        apply Function.support_subset_iff'.mp hs
        exact fun hx => hn ⟨_,X.section_coordinate h a s x hx⟩
      simp only [he,lintegral_zero]
    · rw [h.section_outside hr,lintegral_zero_measure]

end SpacetimeChart
end Curvature.Coarea
