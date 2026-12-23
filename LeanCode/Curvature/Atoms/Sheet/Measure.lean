import Curvature.Atoms.Sheet.Face

/-!
# The measure of an optical level

For `st:strategyoftheproof:bootstrap` and `st:fd156-1:faces`. The face measure of the null face
given by a level of an optical phase is the measure `n dt dA` of that level: both disintegrate
over the clock, and at each time the two areas belong to embedded surfaces with the same range.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Coarea.NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Time.Domain} {t u : M → ℝ} {g : BilinearField I M} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := V) I g J t P j u) [IsManifold I ∞ M]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {a b : ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- A level is second countable. -/
theorem _root_.Curvature.Coarea.sheet_countable (u : M → ℝ) (s : ℝ) :
    SecondCountableTopology (Sheet u s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The area of a section of the face is the area of the section in the leaf. -/
theorem face_area (ho : h.Optical) (hI : HasChartExtensions I I (id : M → M)) (hab : a < b)
    (hJ : J.carrier = Icc a b) (s : ℝ) (r : J) {G : Sheet u s → ℝ≥0∞} (hG : Measurable G) :
    letI := (h.faceAtlas s).charted
    letI := (h.faceAtlas s).manifold
    letI := sheet_countable u s
    (∫⁻ q, G q.val ∂(h.nullFace ho hI hab hJ s).area r.val) =
      ∫⁻ x, G (h.sectionToSheet r s x) ∂h.area r s := by
  letI := (h.faceAtlas s).charted
  letI := (h.faceAtlas s).manifold
  letI := sheet_countable u s
  let F := h.nullFace ho hI hab hJ s
  letI := (F.charts r.val).charted
  letI := (F.charts r.val).manifold
  letI := (h.embedded r s).charted
  letI := (h.embedded r s).manifold
  letI : SecondCountableTopology (Atoms.Section (t ∘ (Subtype.val : Sheet u s → M)) r.val) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hr : range (h.sectionInclusion r s) =
      range ((Subtype.val : Sheet u s → M) ∘
        (Subtype.val : Atoms.Section (t ∘ (Subtype.val : Sheet u s → M)) r.val → Sheet u s)) := by
    rw [h.section_range]
    ext p
    constructor
    · exact fun hp => ⟨⟨⟨p,hp.2⟩,hp.1⟩,rfl⟩
    · rintro ⟨q,rfl⟩
      exact ⟨q.property,q.val.property⟩
  obtain ⟨e,he,hm⟩ := Atoms.exists_isometry (EuclideanSpace.basisFun (Fin 2) ℝ)
    (h.section_smooth r s) (F.section_smooth r.val) (h.section_embedding r s)
    (F.section_embedding r.val) (h.section_injective r s) (F.section_immersion r.val) hr
    (h.section_metric r s) (F.section_metric r.val)
  have hc := hm.lintegral_comp (hG.comp measurable_subtype_coe)
  refine hc.symm.trans (lintegral_congr fun x => congrArg G (Subtype.ext ?_))
  exact congrFun he x

/-- The face measure of an optical level is `n dt dA`. -/
theorem nullFace_measure (ho : h.Optical) (hI : HasChartExtensions I I (id : M → M)) (hab : a < b)
    (hJ : J.carrier = Icc a b) (s : ℝ) :
    letI := (h.faceAtlas s).charted
    letI := (h.faceAtlas s).manifold
    letI := sheet_countable u s
    (h.nullFace ho hI hab hJ s).faceMeasure = h.nuL s := by
  letI := (h.faceAtlas s).charted
  letI := (h.faceAtlas s).manifold
  letI := sheet_countable u s
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  refine ((h.nullFace ho hI hab hJ s).disintegrate hG).2.trans ?_
  rw [h.lintegral_nuL_time s hG,hJ]
  refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  let r' : J := ⟨r,hJ ▸ hr⟩
  have hn : Measurable fun q : Sheet u s => G q * ENNReal.ofReal (h.n q.val) :=
    hG.mul (h.toTemporalSlab.lapse_continuous.measurable.comp measurable_subtype_coe).ennreal_ofReal
  exact (h.face_area ho hI hab hJ s r' hn).trans (h.lintegral_sheetSection s r' hn).symm

end Curvature.Coarea.NullSetting
