import Curvature.Measure.Coarea.NullMeasures.Measures
import Curvature.Measure.Coarea.Background.Extension

/-!
# Both null measures in adapted coordinates

For sc:coarea:null-measures (ii), the formulas hold for every fixed
level. A Borel function on that level is extended by zero to the whole
spacetime before applying the common area formula.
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
open SpacetimeChart

variable [SecondCountableTopology M]

theorem nuT_ambient (s : ℝ) (hf : Measurable f) :
    (∫⁻ q, f q.val ∂h.nuT s) =
      ∫⁻ r in J.carrier, ∫⁻ p, f p ∂h.sectionMeasure r s := by
  refine (h.lintegral_nuT s (hf.comp measurable_subtype_coe)).trans ?_
  exact lintegral_congr fun r => by
    rw [← h.sheetSection_map,lintegral_map hf measurable_subtype_coe]
    rfl

theorem nuT_all_time (s : ℝ) (hf : Measurable f) :
    (∫⁻ q, f q.val ∂h.nuT s) =
      ∫⁻ r : ℝ, ∫⁻ p, f p ∂h.sectionMeasure r s := by
  rw [h.nuT_ambient s hf,← lintegral_indicator J.connected.measurableSet]
  apply lintegral_congr
  intro r
  by_cases hr : r ∈ J.carrier
  · rw [indicator_of_mem hr]
  · rw [indicator_of_notMem hr,h.section_outside hr,lintegral_zero_measure]

theorem nuL_ambient (s : ℝ) (hf : Measurable f) :
    (∫⁻ q, f q.val ∂h.nuL s) =
      ∫⁻ r in J.carrier, ∫⁻ p, f p * ENNReal.ofReal (h.n p) ∂h.sectionMeasure r s :=
  (h.lintegral_nuL s (hf.comp measurable_subtype_coe)).trans
    (h.nuT_ambient s (hf.mul h.toTemporalSlab.lapse_continuous.measurable.ennreal_ofReal))

variable {D : E ≃L[ℝ] (ℝ × ℝ) × Plane} (s : ℝ) (X : SpacetimeChart I J t u D)

theorem nuT_integrand (hf : Measurable f) (hs : Function.support f ⊆ X.target) :
    (∫⁻ q, f q.val ∂h.nuT s) =
      ∫⁻ w : SheetModel, X.areaIntegrand g f (insertLabel D s w) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hm : Measurable (fun w => X.areaIntegrand g f (insertLabel D s w)) :=
    (X.measurable_areaIntegrand h.metric.toSmoothMetric hf).comp
      (insertLabel_smooth D s).continuous.measurable
  rw [h.nuT_all_time s hf,← packLevel_volume.lintegral_comp hm]
  refine Eq.trans ?_ (lintegral_prod _ (hm.comp packLevel_volume.measurable).aemeasurable).symm
  refine lintegral_congr fun r => (X.section_integrand h hf hs r s).trans ?_
  refine lintegral_congr fun y => ?_
  simp only [Function.comp_apply,insertLabel,packLevel.symm_apply_apply]

variable [Nonempty (Sheet u s)]

theorem nuT_local {F : Sheet u s → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q in (X.levelMap s).target, F q ∂h.nuT s) =
      ∫⁻ w in (X.levelMap s).source, F ((X.levelMap s).toFun w) *
        ENNReal.ofReal (X.Jarea g (insertLabel D s w)) := by
  letI := (h.atlas s).charted
  let C := X.levelCoordinates s (h.atlas s)
  let A := (X.levelMap s).target
  have ht : MeasurableSet A := C.target_open.measurableSet
  have hs : MeasurableSet {x | u x = s} :=
    (isClosed_eq (scalar_contMDiff h.smooth_u).continuous continuous_const).measurableSet
  let f := Function.extend Subtype.val (A.indicator F) (fun _ => 0)
  obtain ⟨hf,he,hz⟩ := constant_extension hs (hF.indicator ht) 0
  have hsup : Function.support f ⊆ X.target := by
    refine Function.support_subset_iff'.mpr fun p hp => ?_
    by_cases h : u p = s
    · exact (he ⟨p,h⟩).trans (indicator_of_notMem (show (⟨p,h⟩ : Sheet u s) ∉ A from hp) F)
    · exact hz _ h
  have hC : MeasurableSet (X.levelMap s).source := C.source_measurable
  rw [← lintegral_indicator ht, ← lintegral_indicator hC]
  refine (lintegral_congr (fun q => (he q).symm)).trans ((h.nuT_integrand s X hf hsup).trans ?_)
  apply lintegral_congr
  intro w
  unfold SpacetimeChart.areaIntegrand
  by_cases hw : w ∈ (X.levelMap s).source
  · have h₀ : insertLabel D s w ∈ X.source := hw
    rw [indicator_of_mem h₀,indicator_of_mem hw,← X.level_apply s hw]
    exact congrArg (· * _) ((he _).trans (indicator_of_mem ((X.levelMap s).map_source hw) F))
  · rw [indicator_of_notMem hw,indicator_of_notMem (show insertLabel D s w ∉ X.source from hw)]

theorem nuL_local {F : Sheet u s → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q in (X.levelMap s).target, F q ∂h.nuL s) =
      ∫⁻ w in (X.levelMap s).source, F ((X.levelMap s).toFun w) *
        ENNReal.ofReal (h.n ((X.levelMap s).toFun w).val * X.Jarea g (insertLabel D s w)) := by
  letI := (h.atlas s).charted
  let C := X.levelCoordinates s (h.atlas s)
  have ht : MeasurableSet (X.levelMap s).target := C.target_open.measurableSet
  let G := fun q : Sheet u s => F q * ENNReal.ofReal (h.n q.val)
  have hm : Measurable G :=
    hF.mul (h.toTemporalSlab.lapse_continuous.measurable.comp measurable_subtype_coe).ennreal_ofReal
  rw [← lintegral_indicator ht,h.lintegral_nuL _ (hF.indicator ht)]
  have he : (∫⁻ q, (X.levelMap s).target.indicator F q * ENNReal.ofReal (h.n q.val) ∂h.nuT s) =
      ∫⁻ q in (X.levelMap s).target, G q ∂h.nuT s := by
    rw [← lintegral_indicator ht]
    apply lintegral_congr
    intro q
    by_cases hq : q ∈ (X.levelMap s).target
    · rw [indicator_of_mem hq,indicator_of_mem hq]
    · rw [indicator_of_notMem hq,indicator_of_notMem hq,zero_mul]
  rw [he,h.nuT_local s X hm]
  refine setLIntegral_congr_fun C.source_measurable fun w _ => ?_
  unfold G
  rw [ENNReal.ofReal_mul (h.n_pos _).le,← mul_assoc]

end NullSetting
end Curvature.Coarea
