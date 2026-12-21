import Curvature.Measure.Coarea.NullMeasures.Local

/-!
# Disintegrating one temporal slice by the level parameter

For sc:coarea:null-measures (i), one common spacetime chart provides
the y and (s,y) coordinates. The Hilbert splitting of the spatial
model has unit Jacobian. Every included time is handled separately.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace M] [BorelSpace M]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {f : M → ℝ≥0∞}


def planeBasis := EuclideanSpace.basisFun (Fin 2) ℝ

def NullSetting.spatialSplit : V ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Plane) := by
  have he : finrank ℝ (WithLp 2 (ℝ × Plane)) = finrank ℝ V := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq,finrank_prod,
      finrank_self,h.spatial,finrank_euclideanSpace_fin]
  exact (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × Plane))).reindex (finCongr he)).repr.symm

namespace SpacetimeChart
open Chart

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem frame_split (e : V ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Plane)) :
    (TemporalChart.frame e planeBasis).toBasis = splitBasis (TemporalChart.split e) planeBasis.toBasis := by
  ext i
  cases i with
  | inl i =>
    cases i
    rw [OrthonormalBasis.coe_toBasis,TemporalChart.frame_time,splitBasis,Basis.map_apply,
      Basis.prod_apply]
    simp only [Sum.elim_inl,Function.comp_apply,Basis.singleton_apply]
    rfl
  | inr i =>
    rw [OrthonormalBasis.coe_toBasis,TemporalChart.frame_space,splitBasis_space]
    rfl

variable {D : E ≃L[ℝ] (ℝ × ℝ) × Plane} (X : SpacetimeChart I J t u D)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ V)
local notation "S" => 𝓘(ℝ,V)

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace M] [BorelSpace M]
    [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)] in
theorem slice_weight (e : V ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Plane)) (r : J) [Nonempty (P r)]
    {y : V} (hy : y ∈ X.sliceSource (TemporalChart.split e) r) :
    let Q := TemporalChart.split e
    let z := (splitTime D Q).symm (r.val,y)
    (X.sliceCoordinates Q h r).density b (inducedField S I (j r) g) y =
      h.b (X.toFun z) * X.Jarea g z := by
  intro Q z
  let C := X.sliceCoordinates Q h r
  let H := h.toTemporalSlab.slice_metric r
  have hp (v) (hv : v ≠ 0) : 0 < C.form (inducedField S I (j r) g) y v v :=
    H.positive _ _ ((map_ne_zero_iff _ (C.paramD_injective hy)).mpr hv)
  rw [MetricCoordinates.density,metricDensity_basis b (TemporalChart.frame e planeBasis),
    metricDensity_of_positive (B := C.form (inducedField S I (j r) g) y) _
      (fun _ _ => H.symm _ _ _) hp, frame_split]
  exact X.section_density Q h r hy

theorem lintegral_slice_local (hf : Measurable f) (hs : Function.support f ⊆ X.target)
    (r : J) [Nonempty (P r)] :
    (∫⁻ p, f p ∂h.toTemporalSlab.slice b r) =
      ∫⁻ s : ℝ, ∫⁻ p, f p * ENNReal.ofReal (h.b p) ∂h.sectionMeasure r s := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let e := h.spatialSplit
  let Q := TemporalChart.split e
  let Z := X.sliceCoordinates Q h r
  let G (p : M) := f p * ENNReal.ofReal (h.b p)
  let A (y : V) := (splitTime D Q).symm (r.val,y)
  have hG : Measurable G := hf.mul (scalar_contMDiff h.smooth_b).continuous.measurable.ennreal_ofReal
  have hsG : Function.support G ⊆ X.target := by
    refine Function.support_subset_iff'.mpr fun p hp => ?_
    simp only [G,Function.support_subset_iff'.mp hs p hp,zero_mul]
  have hsup : Function.support (f ∘ j r) ⊆ Z.target := fun _ hz => hs hz
  have hi := (h.toTemporalSlab.slice_metric r).toSmoothMetric.lintegral_volumeMeasure b Z
    (hf.comp (h.embedding r).continuous.measurable) hsup
  have hw : (∫⁻ p, f p ∂h.toTemporalSlab.slice b r) = ∫⁻ y : V, X.areaIntegrand g G (A y) := by
    rw [h.toTemporalSlab.lintegral_slice b r hf]
    refine hi.trans ?_
    rw [show Z.source = X.sliceSource Q r from rfl,← lintegral_indicator (X.slice_open Q r).measurableSet]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ X.sliceSource Q r
    · have hA : A y ∈ X.source := hy
      rw [indicator_of_mem hy, areaIntegrand, indicator_of_mem hA]
      have hY : j r (Z.toFun y) = X.toFun (A y) := X.slice_apply Q h r hy
      have hρ : Z.density b (inducedField S I (j r) g) y = h.b (X.toFun (A y)) * X.Jarea g (A y) := X.slice_weight h b e r hy
      rw [Function.comp_apply,hY,hρ,ENNReal.ofReal_mul (h.b_pos _).le,← mul_assoc]
    · have hA : A y ∉ X.source := hy
      rw [indicator_of_notMem hy,areaIntegrand,indicator_of_notMem hA]
  have hm := MeasurePreserving.symm Q.toHomeomorph.toMeasurableEquiv (TemporalChart.split_volume e)
  have hA : Measurable (fun y : V => X.areaIntegrand g G (A y)) :=
    (X.measurable_areaIntegrand h.metric.toSmoothMetric hG).comp
      ((splitTime D Q).symm.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  rw [hw,← hm.lintegral_comp hA]
  refine (lintegral_prod _ (hA.comp hm.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun s => ?_
  refine Eq.trans ?_ (X.section_integrand h hG hsG r s).symm
  refine lintegral_congr fun y => ?_
  change X.areaIntegrand g G ((splitTime D Q).symm (r.val,Q.symm (s,y))) = _
  rw [splitTime_symm_apply,Q.apply_symm_apply]

include X in
theorem lintegral_slice (hf : Measurable f) (hs : Function.support f ⊆ X.target)
    (r : ℝ) :
    (∫⁻ p, f p ∂h.toTemporalSlab.slice b r) =
      ∫⁻ s : ℝ, ∫⁻ p, f p * ENNReal.ofReal (h.b p) ∂h.sectionMeasure r s := by
  by_cases hr : r ∈ J.carrier
  · let a : J := ⟨r,hr⟩
    cases isEmpty_or_nonempty (P a) with
    | inr H => exact X.lintegral_slice_local h b hf hs a
    | inl H =>
      have he (s) : h.sectionMeasure r s = 0 := by
        rw [h.sectionMeasure_eq a, h.area_empty, Measure.map_zero]
      rw [h.toTemporalSlab.slice_eq b a, h.toTemporalSlab.sliceVolume_empty, Measure.map_zero]
      simp only [he,lintegral_zero_measure,lintegral_zero]
  · simp only [h.toTemporalSlab.slice_outside b hr, h.section_outside hr,
      lintegral_zero_measure, lintegral_zero]

end SpacetimeChart
end Curvature.Coarea
