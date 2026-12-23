import Curvature.ProductSlab.Completed.LevelContinuity
import Curvature.ProductSlab.Faces
import Curvature.ProductSlab.TimeLines

/-!
# Disintegration of the volume over the levels of a phase

For `st:fd160-1:face-limit`. On a time slice the volume is disintegrated over the sections
`w = s` with the factor `b = 1/|dw|`, by the density formula in the adapted charts and a countable
partition. Integration in time gives `dV = b ds dν_s` on the slab `J × ℝ³` with
`dν_s = n dt dA_t`.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coarea
open NullSetting Chart

section General

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    [IsManifold I ∞ M] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace M] [BorelSpace M]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {f : M → ℝ≥0∞}
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ V)

local notation "S" => 𝓘(ℝ,V)

omit [MeasurableSpace V] [BorelSpace V] in
theorem plane_split (hV : finrank ℝ V = 3) : Nonempty (V ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Plane)) := by
  have he : finrank ℝ (WithLp 2 (ℝ × Plane)) = finrank ℝ V := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq,finrank_prod,
      finrank_self,hV,finrank_euclideanSpace_fin]
  exact ⟨(stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × Plane))).reindex (finCongr he)).repr.symm⟩

namespace SpacetimeChart

variable {D : E ≃L[ℝ] (ℝ × ℝ) × Plane} (X : SpacetimeChart I J t u D)

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace M] [BorelSpace M]
    [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)] in
/-- The density of a slice is `b` times the area density of the sections. -/
theorem slice_factor (e : V ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Plane)) (r : J) [Nonempty (P r)]
    {y : V} (hy : y ∈ X.sliceSource (TemporalChart.split e) r) :
    (X.sliceCoordinates (TemporalChart.split e) h r).density b (inducedField S I (j r) g) y =
      h.b (X.toFun ((splitTime D (TemporalChart.split e)).symm (r.val,y))) *
        X.Jarea g ((splitTime D (TemporalChart.split e)).symm (r.val,y)) := by
  let Q := TemporalChart.split e
  let C := X.sliceCoordinates Q h r
  let H := h.toTemporalSlab.slice_metric r
  have hp (v) (hv : v ≠ 0) : 0 < C.form (inducedField S I (j r) g) y v v :=
    H.positive _ _ ((map_ne_zero_iff _ (C.paramD_injective hy)).mpr hv)
  rw [MetricCoordinates.density,metricDensity_basis b (TemporalChart.frame e planeBasis),
    metricDensity_of_positive (B := C.form (inducedField S I (j r) g) y) _
      (fun _ _ => H.symm _ _ _) hp,frame_split]
  exact X.section_density Q h r hy

theorem slice_chart (hf : Measurable f) (hs : Function.support f ⊆ X.target)
    (r : J) [Nonempty (P r)] :
    (∫⁻ x, f (j r x) ∂(h.toTemporalSlab.slice_metric r).toSmoothMetric.volumeMeasure b) =
      ∫⁻ s : ℝ, ∫⁻ p, f p * ENNReal.ofReal (h.b p) ∂h.sectionMeasure r s := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨e⟩ := plane_split h.spatial
  let Q := TemporalChart.split e
  let Z := X.sliceCoordinates Q h r
  let G (p : M) := f p * ENNReal.ofReal (h.b p)
  let A (y : V) := (splitTime D Q).symm (r.val,y)
  have hG : Measurable G :=
    hf.mul (scalar_contMDiff h.smooth_b).continuous.measurable.ennreal_ofReal
  have hsG : Function.support G ⊆ X.target := by
    refine Function.support_subset_iff'.mpr fun p hp => ?_
    simp only [G,Function.support_subset_iff'.mp hs p hp,zero_mul]
  have hsup : Function.support (f ∘ j r) ⊆ Z.target := fun _ hz => hs hz
  have hi := (h.toTemporalSlab.slice_metric r).toSmoothMetric.lintegral_volumeMeasure b Z
    (hf.comp (h.embedding r).continuous.measurable) hsup
  have hw : (∫⁻ x, f (j r x) ∂(h.toTemporalSlab.slice_metric r).toSmoothMetric.volumeMeasure b) =
      ∫⁻ y : V, X.areaIntegrand g G (A y) := by
    refine hi.trans ?_
    rw [show Z.source = X.sliceSource Q r from rfl,
      ← lintegral_indicator (X.slice_open Q r).measurableSet]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ X.sliceSource Q r
    · have hA : A y ∈ X.source := hy
      rw [indicator_of_mem hy,areaIntegrand,indicator_of_mem hA]
      have hY : j r (Z.toFun y) = X.toFun (A y) := X.slice_apply Q h r hy
      have hρ : Z.density b (inducedField S I (j r) g) y =
        h.b (X.toFun (A y)) * X.Jarea g (A y) := X.slice_factor h b e r hy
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

end SpacetimeChart

namespace NullSetting

variable [SecondCountableTopology M]

/-- The coarea formula on a slice. -/
theorem slice_coarea (hf : Measurable f) (r : J) [Nonempty (P r)] :
    (∫⁻ x, f (j r x) ∂(h.toTemporalSlab.slice_metric r).toSmoothMetric.volumeMeasure b) =
      ∫⁻ s : ℝ, ∫⁻ p, f p * ENNReal.ofReal (h.b p) ∂h.sectionMeasure r s := by
  haveI : Nonempty M := ‹Nonempty (P r)›.map (j r)
  obtain ⟨B,hB,hd,hc,hX⟩ := h.chart_partition
  let ν := (h.toTemporalSlab.slice_metric r).toSmoothMetric.volumeMeasure b
  have hj : Measurable (j r) := (h.embedding r).continuous.measurable
  let W (p) := ENNReal.ofReal (h.b p)
  have hW : Measurable W := (scalar_contMDiff h.smooth_b).continuous.measurable.ennreal_ofReal
  let F n := (B n).indicator f
  let G n s := ∫⁻ p, F n p * W p ∂h.sectionMeasure r s
  have hg (n : ℕ) : Measurable (G n) := by
    have hm := h.measurable_lintegral_section ((hf.indicator (hB n)).mul hW)
    exact hm.comp (measurable_const.prodMk measurable_id)
  have hi (n : ℕ) : (∫⁻ x, F n (j r x) ∂ν) = ∫⁻ s : ℝ, G n s := by
    obtain ⟨X,hx⟩ := hX n
    exact X.slice_chart h b (hf.indicator (hB n)) (support_indicator_subset.trans hx) r
  have hsum (p : M) : f p = ∑' n, F n p := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hc.symm ▸ mem_univ p)
    rw [tsum_eq_single n fun m hm => indicator_of_notMem
      (fun hp => (hd hm).le_bot ⟨hp,hn⟩) f]
    exact (indicator_of_mem hn f).symm
  have he (s : ℝ) : (∫⁻ p, f p * W p ∂h.sectionMeasure r s) = ∑' n, G n s := by
    refine Eq.trans (lintegral_congr fun p => ?_) (lintegral_tsum (f := fun n p => F n p * W p)
      fun n => ((hf.indicator (hB n)).mul hW).aemeasurable)
    rw [hsum p,ENNReal.tsum_mul_right]
  calc ∫⁻ x, f (j r x) ∂ν = ∫⁻ x, ∑' n, F n (j r x) ∂ν := lintegral_congr fun x => hsum _
    _ = ∑' n, ∫⁻ x, F n (j r x) ∂ν :=
      lintegral_tsum fun n => ((hf.indicator (hB n)).comp hj).aemeasurable
    _ = ∑' n, ∫⁻ s, G n s := tsum_congr hi
    _ = ∫⁻ s, ∑' n, G n s := (lintegral_tsum fun n => (hg n).aemeasurable).symm
    _ = _ := lintegral_congr fun s => (he s).symm

end NullSetting
end General
end Curvature.Coarea

namespace Curvature.ProductSlab

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The disintegration `dV = b ds dν_s` over the levels `w = s` of a signed phase. -/
theorem Data.vol_disintegration {S : ℝ} (D : Data S) (W : Window S) (σ : Sign) (θ : Sphere) :
    Coarea.SheetDisintegration (D.vol W) (D.null W σ θ).nuL (D.null W σ θ).b := by
  let h := D.null W σ θ
  have hb : Measurable h.b := (Coarea.scalar_contMDiff h.smooth_b).continuous.measurable
  have hn : Measurable h.n := (D.n_continuous W).measurable
  refine ⟨hb,fun p => (h.b_pos p).le,fun f hf => ?_,fun f hf => ?_⟩
  · have hm := hf.mul hb.ennreal_ofReal
    have hq : (fun s => ∫⁻ q, f q.val * ENNReal.ofReal (h.b q.val) ∂h.nuL s) = fun s =>
        ∫⁻ r in W.J.carrier, ∫⁻ p, f p * ENNReal.ofReal (h.b p) * ENNReal.ofReal (h.n p)
          ∂h.sectionMeasure r s := funext fun s => h.nuL_ambient s hm
    rw [hq]
    exact (h.measurable_lintegral_section (hm.mul hn.ennreal_ofReal)).lintegral_prod_left'
  · have hm := hf.mul hb.ennreal_ofReal
    have hs (r : W.J) : ∫⁻ x, f (r,x) * ENNReal.ofReal (D.n W (r,x)) ∂D.μ (D.time W r) =
        ∫⁻ s : ℝ, ∫⁻ p, f p * ENNReal.ofReal (h.b p) * ENNReal.ofReal (h.n p)
          ∂h.sectionMeasure r s := by
      have h₁ := h.slice_coarea (EuclideanSpace.basisFun (Fin 3) ℝ) (hf.mul hn.ennreal_ofReal) r
      have h₂ : D.μ (D.time W r) = (h.toTemporalSlab.slice_metric r).toSmoothMetric.volumeMeasure
          (EuclideanSpace.basisFun (Fin 3) ℝ) :=
        Framed.measure_congr (D.riemannian (D.time W r)) (h.toTemporalSlab.slice_metric r)
          (D.slice_metric W r).symm
      rw [h₂]
      refine h₁.trans (lintegral_congr fun s => lintegral_congr fun p => ?_)
      exact mul_right_comm _ _ _
    rw [D.lintegral_vol W hf]
    simp_rw [hs]
    rw [W.lintegral_dt fun r => ∫⁻ s : ℝ, ∫⁻ p, f p * ENNReal.ofReal (h.b p) *
        ENNReal.ofReal (h.n p) ∂h.sectionMeasure r s,
      lintegral_lintegral_swap (h.measurable_lintegral_section
        (hm.mul hn.ennreal_ofReal)).aemeasurable]
    exact lintegral_congr fun s => (h.nuL_ambient s hm).symm

end Curvature.ProductSlab
