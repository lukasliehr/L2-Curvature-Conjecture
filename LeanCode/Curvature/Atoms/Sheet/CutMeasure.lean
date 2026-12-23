import Curvature.Atoms.Sheet.Cut

/-!
# Level measures on a time window

For `st:strategyoftheproof:bootstrap` and `st:fd156-1:faces`. The section areas of a phase on a
cut are the areas in the slab, since both belong to embedded surfaces with the same range. Hence
the measure `n dt dA` of a level of the cut is the restriction of the measure of the level in
the slab.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Coarea

open NullSetting
open TimeCut (Cut restricted leafCharts leafManifold)
open Temporal (Leaf inclusion)
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t u f : M → ℝ} {J K : Time.Domain}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (C : TimeCut.Structure I t K) (hs : Temporal.Space I g J t) (hK : K.carrier ⊆ J.carrier)
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

local notation "R₄" => (𝓡∂ 4)
local notation "S₃" => 𝓘(ℝ,X)
local notation "D₂" => 𝓘(ℝ,Plane)

private theorem volume_eq_of_eq {P : Type*} [TopologicalSpace P] [ChartedSpace Plane P]
    [IsManifold D₂ ∞ P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    {G G' : BilinearField D₂ P} (hg : IsRiemannian D₂ G) (hg' : IsRiemannian D₂ G')
    (he : G = G') : hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) =
      hg'.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) := by
  subst G'
  rfl

instance leaf_countable (r : J) : SecondCountableTopology (Leaf J t r) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

namespace NullSetting

variable (h : NullSetting (V := X) I g J t (Leaf J t) (inclusion J t) u)

include hs h

/-- The section areas of the cut are those of the slab. -/
theorem cut_section (r : K) (c : ℝ) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    letI := leafManifold (t := t) hK
    ((h.cut C hs hK).sectionMeasure r.val c).map Subtype.val = h.sectionMeasure r.val c := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  let a := h.cut C hs hK
  let r' : J := ⟨r.val,hK r.property⟩
  letI := (a.embedded r c).charted
  letI := (a.embedded r c).manifold
  letI := (h.embedded r' c).charted
  letI := (h.embedded r' c).manifold
  let i : a.sectionDomain r c → M := Subtype.val ∘ a.sectionInclusion r c
  have hi : ContMDiff D₂ I ∞ i := C.smooth.comp (a.section_smooth r c)
  have ei : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal.comp (a.section_embedding r c)
  have hd (q : a.sectionDomain r c) := mfderiv_comp q
    (C.smooth.mdifferentiable (by simp) (a.sectionInclusion r c q))
    ((a.section_smooth r c).mdifferentiable (by simp) q)
  have di (q : a.sectionDomain r c) : Function.Injective (mfderiv D₂ I i q) := by
    rw [hd]
    exact (C.invertible _).injective.comp (a.section_injective r c q)
  have hG : inducedField D₂ R₄ (a.sectionInclusion r c) (C.metric g) = inducedField D₂ I i g := by
    funext q
    ext v w
    exact congrArg₂ (fun x y => g (i q) x y) (DFunLike.congr_fun (hd q) v).symm
      (DFunLike.congr_fun (hd q) w).symm
  have hg : IsRiemannian D₂ (inducedField D₂ I i g) := hG ▸ a.section_metric r c
  have hr : range i = range (h.sectionInclusion r' c) := by
    rw [range_comp,a.section_range,h.section_range]
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · exact fun hp => ⟨⟨p,by rw [mem_preimage,hp.1]; exact r.property⟩,hp,rfl⟩
  obtain ⟨e,he,hm⟩ := Atoms.exists_isometry (EuclideanSpace.basisFun (Fin 2) ℝ) hi
    (h.section_smooth r' c) ei (h.section_embedding r' c) di (h.section_injective r' c) hr hg
    (h.section_metric r' c)
  have hA : a.area r c = hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) :=
    volume_eq_of_eq (a.section_metric r c) hg hG
  rw [a.sectionMeasure_eq r,h.sectionMeasure_eq r',Measure.map_map measurable_subtype_coe
    (a.section_embedding r c).continuous.measurable,hA]
  exact (congrArg (fun k => Measure.map k
    (hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ))) he.symm).trans
    ((Measure.map_map (h.section_embedding r' c).continuous.measurable
      e.continuous.measurable).symm.trans
      (congrArg (Measure.map (h.sectionInclusion r' c)) hm.map_eq))

omit [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] hs in
/-- A section area is carried by its time. -/
theorem section_time [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (r : J) (c : ℝ) :
    ∀ᵐ p ∂h.sectionMeasure r.val c, t p = r.val := by
  have hm : MeasurableSet {p | t p = r.val} :=
    (isClosed_eq h.clock.continuous continuous_const).measurableSet
  rw [h.sectionMeasure_eq]
  refine (ae_map_iff (h.section_embedding r c).continuous.measurable.aemeasurable hm).mpr
    (Eventually.of_forall fun q => ?_)
  have hq : h.sectionInclusion r c q ∈ h.sectionSet r.val c := by
    rw [← h.section_range]
    exact mem_range_self q
  exact hq.1

/-- The level measure of the cut is the restricted level measure. -/
theorem cut_measure (c : ℝ) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    letI := leafManifold (t := t) hK
    ((h.cut C hs hK).nuL c).map (fun q => q.val.val) =
      ((h.nuL c).map Subtype.val).restrict {p | t p ∈ K.carrier} := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  let a := h.cut C hs hK
  have hKm : MeasurableSet K.carrier := K.connected.measurableSet
  have hJm : MeasurableSet J.carrier := J.connected.measurableSet
  have hK' : MeasurableSet {p | t p ∈ K.carrier} :=
    h.clock.continuous.measurable hKm
  have hn : Measurable fun p => ENNReal.ofReal (h.n p) :=
    h.toTemporalSlab.lapse_continuous.measurable.ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFi := hF.indicator hK'
  let G (r : ℝ) : ℝ≥0∞ := ∫⁻ p, F p * ENNReal.ofReal (h.n p) ∂h.sectionMeasure r c
  have hl : (∫⁻ p, F p ∂((a.nuL c).map fun q => q.val.val)) = ∫⁻ r in K.carrier, G r := by
    refine (lintegral_map hF (measurable_subtype_coe.comp measurable_subtype_coe)).trans ?_
    refine (a.nuL_ambient c (hF.comp measurable_subtype_coe)).trans ?_
    refine setLIntegral_congr_fun hKm fun r hr => ?_
    refine Eq.trans ?_ (congrArg (fun μ => ∫⁻ p, F p * ENNReal.ofReal (h.n p) ∂μ)
      (h.cut_section C hs hK ⟨r,hr⟩ c))
    refine Eq.trans ?_ (lintegral_map (f := fun p => F p * ENNReal.ofReal (h.n p)) (hF.mul hn)
      measurable_subtype_coe).symm
    refine lintegral_congr fun p => ?_
    exact congrArg (fun x => F p.val * ENNReal.ofReal x) (h.cut_n C hs hK p)
  have hr : (∫⁻ p in {p | t p ∈ K.carrier}, F p ∂((h.nuL c).map Subtype.val)) =
      ∫⁻ r in J.carrier, K.carrier.indicator G r := by
    rw [← lintegral_indicator hK',lintegral_map hFi measurable_subtype_coe]
    refine (h.nuL_ambient c hFi).trans ?_
    refine setLIntegral_congr_fun hJm fun r hr => ?_
    by_cases hk : r ∈ K.carrier
    · rw [indicator_of_mem hk]
      refine lintegral_congr_ae ?_
      filter_upwards [h.section_time ⟨r,hr⟩ c] with p hp
      have hp' : p ∈ {p | t p ∈ K.carrier} := by
        rw [mem_setOf_eq,hp]
        exact hk
      rw [indicator_of_mem hp']
    · rw [indicator_of_notMem hk]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [h.section_time ⟨r,hr⟩ c] with p hp
      have hp' : p ∉ {p | t p ∈ K.carrier} := by
        rw [mem_setOf_eq,hp]
        exact hk
      rw [indicator_of_notMem hp',zero_mul]
  rw [hl,hr,lintegral_indicator hKm,Measure.restrict_restrict hKm,
    inter_eq_left.mpr hK]

end NullSetting

/-- The face measure of the cut is the restricted face measure. -/
theorem SignedPhase.cut_face {σ : ℝ}
    (h : SignedPhase (V := X) I g J t (Leaf J t) (inclusion J t) σ u) (c : ℝ) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    letI := leafManifold (t := t) hK
    ((h.cut C hs hK).face c).map Subtype.val = (h.face c).restrict {p | t p ∈ K.carrier} := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  exact (Measure.map_map measurable_subtype_coe measurable_subtype_coe).trans
    (h.null.cut_measure C hs hK (-σ * c))

end Curvature.Coarea
