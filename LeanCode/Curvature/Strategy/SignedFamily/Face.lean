import Curvature.Atoms.Setting.FaceCut
import Curvature.Strategy.SignedFamily.Basic
import Curvature.Strategy.SignedFamily.Section

/-!
# Faces of a signed phase family

For `st:improve2:phases`. On a strip of positive length a phase is a signed phase of the restricted
slab. Its levels are embedded null hypersurfaces with boundary in the two caps, with the normalized
generator `ℓ = T + σN` and the measure `n dt dA_t`. For a singleton strip the face measure is zero.
The sections are embedded surfaces at every retained time.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.SignedFamily

open Angular (Sphere)
open Coarea (leafInclusion leafLevel leaf_countable sliceGradient slope)
open Harmonic (X)
open Temporal (Leaf inclusion)
open TimeCut (Cut restricted leafCharts leafManifold)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {Γ : Type v} [MeasurableSpace Γ]
    {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ} {T : ℝ} {hT : 0 < T}
    [∀ s : Time.Domain.closedInterval hT, ChartedSpace X (Leaf (Time.Domain.closedInterval hT) t s)]
    [∀ s : Time.Domain.closedInterval hT,
      IsManifold 𝓘(ℝ,X) ∞ (Leaf (Time.Domain.closedInterval hT) t s)]
    {D : PhaseSlab g t hT} {ν : Measure Γ} (F : SignedFamily D ν) {γ : Γ} (θ : Sphere)

omit [IsManifold (𝓡∂ 4) ∞ M] [BorelSpace M] [SecondCountableTopology M]
  [∀ s : Time.Domain.closedInterval hT,
    IsManifold 𝓘(ℝ,X) ∞ (Leaf (Time.Domain.closedInterval hT) t s)] in
theorem interval_subset (h : F.birth γ < T) :
    (Time.Domain.closedInterval h).carrier ⊆ (Time.Domain.closedInterval hT).carrier :=
  Icc_subset_Icc (F.birth_mem γ).1 le_rfl

/-- The manifold structure of a strip of positive length. -/
def cutting (h : F.birth γ < T) :
    TimeCut.Structure (𝓡∂ 4) t (Time.Domain.closedInterval h) :=
  haveI : IsManifold (𝓡∂ 4) 1 M := .of_le (n := ∞) (by simp)
  TimeCut.restrict D.space (F.interval_subset h)

omit [BorelSpace M] [SecondCountableTopology M] in
/-- The phase on its strip is a signed phase of the restricted slab. -/
theorem phase (h : F.birth γ < T) :
    letI := (F.cutting h).charts
    letI := leafCharts (t := t) (F.interval_subset h)
    Coarea.SignedPhase (V := X) (𝓡∂ 4) ((F.cutting h).metric g) (Time.Domain.closedInterval h)
      (restricted t _) (Leaf _ (restricted t (Time.Domain.closedInterval h)))
      (inclusion _ (restricted t _)) (F.sign γ).val (F.u γ θ ∘ Subtype.val) := by
  let C := F.cutting h
  letI := C.charts
  letI := leafCharts (t := t) (F.interval_subset h)
  have hg := D.space.slab.metric
  have ht := D.space.slab.clock
  have hs := C.slope hg ht (F.smooth γ θ).mdifferentiable
  refine ⟨(C.temporalSpace D.space (F.interval_subset h)).slab,D.clock.comp C.extensions,
    (F.smooth γ θ).comp C.extensions,(F.sign γ).property,
    fun p => (F.positive γ θ p.val p.property.1).trans_eq (hs p).symm,fun p => ?_⟩
  refine (C.scalar_deriv (F.smooth γ θ).mdifferentiable p _).trans ?_
  refine (congrArg (mvfderiv A₄ (F.u γ θ) p.val) (C.normal hg ht p)).trans ?_
  exact (F.signed γ θ p.val p.property.1).trans (congrArg (-(F.sign γ).val * ·) (hs p).symm)

/-- The measure `dν_H = n dt dA_t` of a level, extended by zero to the caps. It is zero for a
singleton strip. -/
def faceMeasure (γ : Γ) (θ : Sphere) (v : ℝ) : Measure M := by
  classical exact if h : F.birth γ < T then
    letI := (F.cutting h).charts
    letI := (F.cutting h).manifold
    letI := leafCharts (t := t) (F.interval_subset h)
    letI := leafManifold (t := t) (F.interval_subset h)
    ((F.phase θ h).face v).map Subtype.val
  else 0

theorem faceMeasure_singleton (hγ : F.birth γ = T) (v : ℝ) : F.faceMeasure γ θ v = 0 :=
  dif_neg hγ.not_lt

omit [IsManifold (𝓡∂ 4) ∞ M] [BorelSpace M] [SecondCountableTopology M]
  [∀ s : Time.Domain.closedInterval hT,
    IsManifold 𝓘(ℝ,X) ∞ (Leaf (Time.Domain.closedInterval hT) t s)] in
/-- The positivity of the slice gradient on the retained slices. -/
theorem slice_positive {r : Time.Domain.closedInterval hT} (hr : F.birth γ ≤ r.val)
    (x : Leaf (Time.Domain.closedInterval hT) t r) : 0 < slope (𝓡∂ 4) g t (F.u γ θ) x.val :=
  F.positive γ θ x.val (hr.trans_eq x.property.symm)

omit [BorelSpace M] [SecondCountableTopology M] in
/-- At every retained time, including both caps, a section is an embedded surface of the slice. -/
theorem section_embedded (θ : Sphere) {r : Time.Domain.closedInterval hT}
    (hr : F.birth γ ≤ r.val) (v : ℝ) :
    IsEmbeddedSlice (V := X) ℝ Coarea.NullSetting.Plane
      (leafLevel (Time.Domain.closedInterval hT) t (F.u γ θ) r v) :=
  D.space.slab.leaf_embedded (F.smooth γ θ) (F.slice_positive θ hr) v

/-- The induced area of the section `P_{r,v}` as a measure on the slab, zero before the birth and
outside the interval. -/
def sectionArea (γ : Γ) (θ : Sphere) (r v : ℝ) : Measure M := by
  classical exact if h : F.birth γ ≤ r ∧ r ≤ T then
    let s : Time.Domain.closedInterval hT := ⟨r,(F.birth_mem γ).1.trans h.1,h.2⟩
    D.space.slab.leafArea (F.smooth γ θ) (F.slice_positive (r := s) θ h.1) v
  else 0

variable [T2Space M]

/-- The null face `H_{γ,ω,v}` of a strip of positive length, in the coordinates of the slab. -/
def face (h : F.birth γ < T) (v : ℝ) : Atoms.Face.{u} g (Time.Domain.closedInterval hT) t T :=
  let C := F.cutting h
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (F.interval_subset h)
  letI := leafManifold (t := t) (F.interval_subset h)
  let a := F.phase θ h
  letI := (a.null.faceAtlas (-(F.sign γ).val * v)).charted
  letI := (a.null.faceAtlas (-(F.sign γ).val * v)).manifold
  letI := Coarea.sheet_countable (Coarea.oriented (F.sign γ).val
    (F.u γ θ ∘ (Subtype.val : Cut t (Time.Domain.closedInterval h) → M))) (-(F.sign γ).val * v)
  { birth := ⟨F.birth γ,F.birth_mem γ⟩
    before := h
    carrier := Coarea.Sheet (Coarea.oriented (F.sign γ).val
      (F.u γ θ ∘ (Subtype.val : Cut t (Time.Domain.closedInterval h) → M))) (-(F.sign γ).val * v)
    j := fun q => q.val.val
    face := Atoms.NullFace.of_cut C D.space.slab.metric D.clock D.space.slab.timelike
      (a.null.nullFace a.optical C.atlas h rfl (-(F.sign γ).val * v)) }

/-- The face is the level of the phase in its strip. -/
theorem face_range (h : F.birth γ < T) (v : ℝ) :
    range (F.face θ h v).j = F.level γ θ v := by
  let C := F.cutting h
  letI := C.charts
  letI := leafCharts (t := t) (F.interval_subset h)
  let a := F.phase θ h
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.val.property.1,(a.level v).ge q.property⟩
  · rintro ⟨hp,hv⟩
    exact ⟨⟨⟨p,hp,(D.space.slab.values p).2⟩,(a.level v).le hv⟩,rfl⟩

/-- The normalized generator of the face is `ℓ = T + σN`. -/
theorem face_generator (h : F.birth γ < T) (v : ℝ) (q : (F.face θ h v).carrier) :
    (F.face θ h v).face.L q = F.ell γ θ ((F.face θ h v).j q) := by
  let C := F.cutting h
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (F.interval_subset h)
  letI := leafManifold (t := t) (F.interval_subset h)
  let a := F.phase θ h
  letI := (a.null.faceAtlas (-(F.sign γ).val * v)).charted
  letI := (a.null.faceAtlas (-(F.sign γ).val * v)).manifold
  letI := Coarea.sheet_countable (Coarea.oriented (F.sign γ).val
    (F.u γ θ ∘ (Subtype.val : Cut t (Time.Domain.closedInterval h) → M))) (-(F.sign γ).val * v)
  have hg := D.space.slab.metric
  have ht := D.space.slab.clock
  have hu := (F.smooth γ θ).mdifferentiable
  let q' : Coarea.Sheet (Coarea.oriented (F.sign γ).val (F.u γ θ ∘
      (Subtype.val : Cut t (Time.Domain.closedInterval h) → M))) (-(F.sign γ).val * v) := q
  refine (Atoms.NullFace.cut_generator C (F.face θ h v).face q).symm.trans ?_
  refine (congrArg (mfderiv A₄ A₄ Subtype.val q'.val)
    ((a.null.nullFace_L a.optical C.atlas h rfl (-(F.sign γ).val * v) q').trans
      (a.null_L q'.val))).trans ?_
  rw [map_add,map_smul,C.slice_gradient hg ht hu,C.slope hg ht hu]
  refine (congrArg (· + _) (C.normal hg ht q'.val)).trans ?_
  change normal A₄ g t q'.val.val + _ = normal A₄ g t q'.val.val + (F.sign γ).val •
    (slope A₄ g t (F.u γ θ) q'.val.val)⁻¹ • sliceGradient A₄ g t (F.u γ θ) q'.val.val
  rw [smul_smul,div_eq_mul_inv]

/-- The surface measure of the face is the measure `n dt dA_t` of the level. -/
theorem face_measure (h : F.birth γ < T) (v : ℝ) :
    (F.face θ h v).face.faceMeasure.map (F.face θ h v).j = F.faceMeasure γ θ v := by
  let C := F.cutting h
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (F.interval_subset h)
  letI := leafManifold (t := t) (F.interval_subset h)
  let a := F.phase θ h
  letI := (a.null.faceAtlas (-(F.sign γ).val * v)).charted
  letI := (a.null.faceAtlas (-(F.sign γ).val * v)).manifold
  letI := Coarea.sheet_countable (Coarea.oriented (F.sign γ).val
    (F.u γ θ ∘ (Subtype.val : Cut t (Time.Domain.closedInterval h) → M))) (-(F.sign γ).val * v)
  have he : (F.face θ h v).face.faceMeasure = a.null.nuL (-(F.sign γ).val * v) :=
    (Atoms.NullFace.cut_measure C (F.face θ h v).face).symm.trans
      (a.null.nullFace_measure a.optical C.atlas h rfl (-(F.sign γ).val * v))
  have hm : F.faceMeasure γ θ v = (a.face v).map Subtype.val := dif_pos h
  rw [hm,Coarea.SignedPhase.face,Measure.map_map measurable_subtype_coe measurable_subtype_coe]
  exact congrArg (Measure.map _) he

/-- The section gradient on the face is the projected slice gradient. -/
theorem face_gradient (h : F.birth γ < T) (v : ℝ) {f : M → ℝ} (hf : SmoothScalar A₄ f)
    (q : (F.face θ h v).carrier) :
    (F.face θ h v).face.sectionGradient (f ∘ (F.face θ h v).j) q =
      F.angularLength γ θ f ((F.face θ h v).j q) := by
  have hz : (F.face θ h v).face.screenGradient f q = F.angular γ θ f ((F.face θ h v).j q) := by
    rw [(F.face θ h v).face.screenGradient_eq (n := (F.sign γ).val • F.N γ θ ((F.face θ h v).j q))
      (F.face_generator θ h v q),angular,map_smul,smul_eq_mul,smul_smul,mul_right_comm,F.sign_sq,
      one_mul]
  rw [(F.face θ h v).face.sectionGradient_eq hf,hz]
  rfl

omit [T2Space M] in
/-- The section areas of the strip phase are the areas of the sections in the slab. -/
theorem sectionArea_eq (h : F.birth γ < T) {r : ℝ} (hr : r ∈ Icc (F.birth γ) T) (v : ℝ) :
    letI := (F.cutting h).charts
    letI := (F.cutting h).manifold
    letI := leafCharts (t := t) (F.interval_subset h)
    letI := leafManifold (t := t) (F.interval_subset h)
    ((F.phase θ h).sectionArea r v).map Subtype.val = F.sectionArea γ θ r v := by
  let C := F.cutting h
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (F.interval_subset h)
  letI := leafManifold (t := t) (F.interval_subset h)
  let a := (F.phase θ h).null
  let c := -(F.sign γ).val * v
  let r' : Time.Domain.closedInterval h := ⟨r,hr⟩
  let s : Time.Domain.closedInterval hT := ⟨r,(F.birth_mem γ).1.trans hr.1,hr.2⟩
  letI := (a.embedded r' c).charted
  letI := (a.embedded r' c).manifold
  have hs := F.slice_positive (r := s) θ hr.1
  letI := (D.space.slab.leaf_embedded (F.smooth γ θ) hs v).charted
  letI := (D.space.slab.leaf_embedded (F.smooth γ θ) hs v).manifold
  let i : a.sectionDomain r' c → M := Subtype.val ∘ a.sectionInclusion r' c
  have hi : ContMDiff 𝓘(ℝ,Coarea.NullSetting.Plane) A₄ ∞ i := C.smooth.comp (a.section_smooth r' c)
  have ei : Topology.IsEmbedding i :=
    Topology.IsEmbedding.subtypeVal.comp (a.section_embedding r' c)
  have hd (q : a.sectionDomain r' c) := mfderiv_comp q
    (C.smooth.mdifferentiable (by simp) (a.sectionInclusion r' c q))
    ((a.section_smooth r' c).mdifferentiable (by simp) q)
  have di (q : a.sectionDomain r' c) :
      Function.Injective (mfderiv 𝓘(ℝ,Coarea.NullSetting.Plane) A₄ i q) := by
    rw [hd]
    exact (C.invertible _).injective.comp (a.section_injective r' c q)
  have hG : inducedField 𝓘(ℝ,Coarea.NullSetting.Plane) A₄ (a.sectionInclusion r' c) (C.metric g) =
      inducedField 𝓘(ℝ,Coarea.NullSetting.Plane) A₄ i g := by
    funext q
    ext v w
    exact congrArg₂ (fun x y => g (i q) x y) (DFunLike.congr_fun (hd q) v).symm
      (DFunLike.congr_fun (hd q) w).symm
  have hg : IsRiemannian 𝓘(ℝ,Coarea.NullSetting.Plane)
      (inducedField 𝓘(ℝ,Coarea.NullSetting.Plane) A₄ i g) := hG ▸ a.section_metric r' c
  have he : range i = range (leafInclusion (Time.Domain.closedInterval hT) t (F.u γ θ) s v) := by
    rw [range_comp,a.section_range,Coarea.leafInclusion_range]
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq.1,((F.phase θ h).level v).ge hq.2⟩
    · rintro ⟨hp,hv⟩
      exact ⟨⟨p,by change t p ∈ Icc _ _; rw [hp]; exact hr⟩,⟨hp,((F.phase θ h).level v).le hv⟩,rfl⟩
  have hA : a.area r' c =
      hg.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) :=
    Coarea.volume_congr (a.section_metric r' c) hg hG
  have hS : F.sectionArea γ θ r v = D.space.slab.leafArea (F.smooth γ θ) hs v := dif_pos hr
  rw [hS,Coarea.SignedPhase.sectionArea,a.sectionMeasure_eq r',Measure.map_map
    measurable_subtype_coe (a.section_embedding r' c).continuous.measurable,hA]
  exact Coarea.area_same_range hi (D.space.slab.leaf_immersed (F.smooth γ θ) hs v).1 ei
    (Coarea.leafInclusion_embedding s v) di (D.space.slab.leaf_injective (F.smooth γ θ) hs v) he hg
    (D.space.slab.leaf_metric (F.smooth γ θ) hs v)

omit [T2Space M] in
/-- `dν_H = n dt dA_t` over the closed strip. For a singleton strip both sides are zero. -/
theorem lintegral_faceMeasure (γ : Γ) (v : ℝ) {G : M → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, G p ∂F.faceMeasure γ θ v) = ∫⁻ r in Icc (F.birth γ) T,
      ∫⁻ p, G p * ENNReal.ofReal (lapse A₄ g t p) ∂F.sectionArea γ θ r v := by
  rcases (F.birth_mem γ).2.lt_or_eq with h | h
  · let C := F.cutting h
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (F.interval_subset h)
    letI := leafManifold (t := t) (F.interval_subset h)
    have hm : F.faceMeasure γ θ v = ((F.phase θ h).face v).map Subtype.val := dif_pos h
    have hn := D.space.slab.lapse_continuous.measurable.ennreal_ofReal
    rw [hm,lintegral_map hG measurable_subtype_coe]
    refine ((F.phase θ h).lintegral_face v (hG.comp measurable_subtype_coe)).trans ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    rw [← F.sectionArea_eq θ h hr v]
    refine Eq.trans ?_ (lintegral_map (hG.mul hn) measurable_subtype_coe).symm
    refine lintegral_congr fun p => ?_
    exact congrArg (fun x => G p.val * ENNReal.ofReal x)
      (C.lapse D.space.slab.metric D.space.slab.clock p)
  · rw [F.faceMeasure_singleton θ h,lintegral_zero_measure,h,Icc_self,Measure.restrict_singleton]
    simp

omit [T2Space M] in
/-- Every time slice, in particular each cap, is null for the face measure. -/
theorem faceMeasure_time (γ : Γ) (v r : ℝ) : F.faceMeasure γ θ v {p | t p = r} = 0 := by
  rcases (F.birth_mem γ).2.lt_or_eq with h | h
  · let C := F.cutting h
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (F.interval_subset h)
    letI := leafManifold (t := t) (F.interval_subset h)
    have hm : F.faceMeasure γ θ v = ((F.phase θ h).face v).map Subtype.val := dif_pos h
    rw [hm,Measure.map_apply measurable_subtype_coe
      (isClosed_eq D.space.slab.clock.continuous continuous_const).measurableSet]
    exact (F.phase θ h).face_time v r
  · rw [F.faceMeasure_singleton θ h]
    rfl

end Curvature.Strategy.SignedFamily
