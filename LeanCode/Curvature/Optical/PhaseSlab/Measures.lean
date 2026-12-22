import Curvature.Optical.PhaseSlab.Continuity
import Curvature.Optical.PhaseSlab.Regular

/-!
# Slice volumes and section areas

For `st:fm136-1:optical-slab`. The slice volume is the volume of `h(t)` and the section area is
the area of the metric induced on `{u_ω = s} ∩ Σ_t`, both regarded as measures on Σ. Outside of the
slab and on empty sections they vanish. The coarea formula reads `dμ_t = ds (b dA)`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A]

section Slice

variable [MeasurableSpace E] [BorelSpace E] (D : NormalSlab J E M) {t : ℝ}
    {χ : OpenPartialHomeomorph M E} {f : M → ℝ≥0∞}

open Classical in
/-- The slice volume `dμ_t` of the metric `h(t)`. It is zero at times outside of the slab. -/
def sliceVolume (t : ℝ) : Measure M :=
  if ht : t ∈ J.carrier then
    (D.riemannian t ht).toSmoothMetric.volumeMeasure (stdOrthonormalBasis ℝ E) else 0

/-- The slice volume does not depend on the basis of the model. -/
theorem sliceVolume_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : OrthonormalBasis ι ℝ E)
    (ht : t ∈ J.carrier) :
    sliceVolume D t = (D.riemannian t ht).toSmoothMetric.volumeMeasure a :=
  (dif_pos ht).trans ((D.riemannian t ht).toSmoothMetric.volumeMeasure_basis _ a)

theorem sliceVolume_outside (ht : t ∉ J.carrier) : sliceVolume D t = 0 := dif_neg ht

/-- The slice volume is locally finite and σ-finite. -/
theorem sliceVolume_properties (t : ℝ) : IsLocallyFiniteMeasure (sliceVolume D t) ∧
    (∀ K, IsCompact K → sliceVolume D t K < ⊤) ∧ SigmaFinite (sliceVolume D t) := by
  by_cases ht : t ∈ J.carrier
  · rw [sliceVolume_eq D (stdOrthonormalBasis ℝ E) ht]
    exact (D.riemannian t ht).toSmoothMetric.volumeMeasure_properties _
  · rw [sliceVolume_outside D ht]
    exact ⟨inferInstance,fun _ _ => by simp,inferInstance⟩

/-- The density of the slice volume in a chart. -/
def density (χ : OpenPartialHomeomorph M E) (z : ℝ × E) : ℝ :=
  metricDensity (stdOrthonormalBasis ℝ E) (D.spatialIn χ z)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace E]
  [BorelSpace E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem density_continuousOn (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContinuousOn (density D χ) (J.carrier ×ˢ χ.target) := fun _ hz =>
  (metricDensity_continuous _).continuousAt.comp_continuousWithinAt
    ((D.smooth_spatialIn hz hχ).continuousWithinAt.mono fun _ hw => ⟨hw.1,mem_univ _⟩)

/-- The slice volume in a chart. -/
theorem lintegral_sliceVolume (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (ht : t ∈ J.carrier)
    (hf : Measurable f) (hs : Function.support f ⊆ χ.source) :
    ∫⁻ x, f x ∂sliceVolume D t =
      ∫⁻ y in χ.target, f (χ.symm y) * ENNReal.ofReal (density D χ (t,y)) := by
  rw [sliceVolume_eq D (stdOrthonormalBasis ℝ E) ht,
    (D.riemannian t ht).toSmoothMetric.lintegral_volumeMeasure _
      (MetricCoordinates.fromAtlas hχ) hf hs]
  refine setLIntegral_congr_fun χ.open_target.measurableSet fun y hy => ?_
  exact congrArg (fun B => f (χ.symm y) * ENNReal.ofReal (metricDensity _ B))
    (MetricCoordinates.fromAtlas_form hχ (D.h t) hy)

end Slice

section Section

variable {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {t s : ℝ} {θ : A}
    {f : M → ℝ≥0∞}

open Classical in
/-- The area `dA_{t,s,ω}` of the section `{u_ω = s} ∩ Σ_t` for the induced metric, as a measure on
the slice. It is zero outside of the slab. -/
def sectionArea (t s : ℝ) (θ : A) : Measure M :=
  if h : t ∈ J.carrier ∧ θ ∈ O then ((regular P h.1 h.2).area s).map Subtype.val else 0

theorem sectionArea_eq (ht : t ∈ J.carrier) (hθ : θ ∈ O) (s : ℝ) :
    sectionArea P t s θ = ((regular P ht hθ).area s).map Subtype.val := dif_pos ⟨ht,hθ⟩

theorem sectionArea_outside (h : ¬(t ∈ J.carrier ∧ θ ∈ O)) : sectionArea P t s θ = 0 := dif_neg h

theorem lintegral_sectionArea (ht : t ∈ J.carrier) (hθ : θ ∈ O) {f : M → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂sectionArea P t s θ =
      ∫⁻ x : Coarea.RegularLevel.level univ (fun x => P.u (t,x,θ)) s, f x.val
        ∂(regular P ht hθ).area s := by
  rw [sectionArea_eq P ht hθ,lintegral_map hf measurable_subtype_coe]

/-- The section area is carried by the section. -/
theorem sectionArea_compl (t s : ℝ) (θ : A) : sectionArea P t s θ (cut P t s θ)ᶜ = 0 := by
  by_cases h : t ∈ J.carrier ∧ θ ∈ O
  · have hc : IsClosed (cut P t s θ) :=
      isClosed_eq (slice_smooth P h.2 h.1).continuous continuous_const
    rw [sectionArea_eq P h.1 h.2,Measure.map_apply measurable_subtype_coe
      hc.measurableSet.compl]
    have he : (Subtype.val : Coarea.RegularLevel.level univ (fun x => P.u (t,x,θ)) s → M) ⁻¹'
        (cut P t s θ)ᶜ = ∅ := eq_empty_of_forall_notMem fun x hx => hx x.property.2
    rw [he,measure_empty]
  · rw [sectionArea_outside P h]
    rfl

/-- Empty sections have zero area. -/
theorem sectionArea_empty (h : cut P t s θ = ∅) : sectionArea P t s θ = 0 := by
  have h0 := sectionArea_compl P t s θ
  rwa [h,compl_empty,Measure.measure_univ_eq_zero] at h0

/-- The section area is locally finite and σ-finite. -/
theorem sectionArea_properties (t s : ℝ) (θ : A) :
    (∀ K, IsCompact K → sectionArea P t s θ K < ⊤) ∧ SigmaFinite (sectionArea P t s θ) := by
  by_cases h : t ∈ J.carrier ∧ θ ∈ O
  · have hc : IsClosed (Coarea.RegularLevel.level univ (fun x => P.u (t,x,θ)) s) := by
      have h1 := (isClosed_eq (slice_smooth P h.2 h.1).continuous
        (continuous_const (y := s)))
      convert h1 using 1
      exact Set.ext fun x => ⟨fun hx => hx.2,fun hx => ⟨mem_univ _,hx⟩⟩
    obtain ⟨-,h2,h3⟩ := (regular P h.1 h.2).area_properties s
    rw [sectionArea_eq P h.1 h.2]
    have he := MeasurableEmbedding.subtype_coe hc.measurableSet
    refine ⟨fun K hK => ?_,he.sigmaFinite_map⟩
    rw [he.map_apply]
    exact h2 _ (hc.isClosedEmbedding_subtypeVal.isCompact_preimage hK)
  · rw [sectionArea_outside P h]
    exact ⟨fun _ _ => by simp,inferInstance⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- The coarea formula `dμ_t = ds (b dA_{t,s,ω})`. -/
theorem coarea_slice (ht : t ∈ J.carrier) (hθ : θ ∈ O) (hf : Measurable f) :
    ∫⁻ x, f x ∂sliceVolume D t =
      ∫⁻ s, ∫⁻ x, f x * ENNReal.ofReal (P.b (t,x) θ) ∂sectionArea P t s θ := by
  have h := ((regular P ht hθ).coarea (stdOrthonormalBasis ℝ E) hf).2
  have hb : Measurable fun x : M => ENNReal.ofReal (P.b (t,x) θ) := by
    refine (continuousOn_univ.mp ?_).measurable.ennreal_ofReal
    have hc := ((regular P ht hθ).smooth_lapse).continuousOn
    exact hc.congr fun x _ => (regular_lapse P ht hθ x).symm
  rw [Measure.restrict_univ,← sliceVolume_eq D _ ht] at h
  rw [h]
  refine lintegral_congr fun s => ?_
  rw [lintegral_sectionArea P ht hθ (f := fun x => f x * ENNReal.ofReal (P.b (t,x) θ))
    (hf.mul hb)]
  exact lintegral_congr fun x => congrArg (fun r => f x.val * ENNReal.ofReal r)
    (regular_lapse P ht hθ x.val)

end Section

end Curvature.Optical.PhaseSlab
