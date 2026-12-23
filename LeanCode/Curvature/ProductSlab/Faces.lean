import Curvature.Atoms.Sheet.Gradient
import Curvature.Atoms.Sheet.Measure
import Curvature.ProductSlab.Restrict

/-!
# Geometry and measure of the labelled faces

Lemma `st:fd156-1:faces`. Over its own strip `[r,r'] × ℝ³` a face is a whole level of an optical
phase, hence an embedded null hypersurface with boundary in the two caps, with atlas and local
extensions from charts of the strip. Its sections are embedded spacelike surfaces, and its
generator is `ℓ = T + σN_σ`. The measure is `n dt dA_t`, so single times are null.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Coarea (Sheet)
open Coarea.NullSetting (Plane)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.ReferenceCut

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)
local notation "D₂" => 𝓘(ℝ,Plane)

variable {S : ℝ} {W : Window S}

namespace Data

variable (D : Data S) (σ : Sign) (θ : Sphere) (c : ℝ)

theorem w_smooth (W : Window S) : SmoothScalar A (D.w W σ θ) := (D.phase W σ θ).smooth_oriented

theorem w_continuous (W : Window S) : Continuous (D.w W σ θ) :=
  (Coarea.scalar_contMDiff (D.w_smooth σ θ W)).continuous

/-- The level measure is carried by its level. -/
theorem level_mem : ∀ᵐ q ∂D.level W σ θ c, D.w W σ θ q = c := by
  have hm : MeasurableSet {q | D.w W σ θ q = c} :=
    (isClosed_eq (D.w_continuous σ θ W) continuous_const).measurableSet
  exact (ae_map_iff measurable_subtype_coe.aemeasurable hm).mpr
    (Eventually.of_forall fun q => q.property)

/-- Single times are null for the level measure. -/
theorem level_time (s : ℝ) : D.level W σ θ c {q | q.1.val = s} = 0 :=
  (Measure.map_apply measurable_subtype_coe
    (time_measurable W.J (measurableSet_singleton s))).trans ((D.null W σ θ).nuL_section c s)

/-- The induced area of the section `{w = c}` of the slice at time t, as a measure on `ℝ³`. -/
def area (W : Window S) (σ : Sign) (θ : Sphere) (c : ℝ) (t : W.J) : Measure Space :=
  ((D.null W σ θ).area t c).map Subtype.val

/-- The level measure is `n dt dA_t`. -/
theorem lintegral_level {F : W.J × Space → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂D.level W σ θ c) =
      ∫⁻ t, ∫⁻ x, F (t,x) * ENNReal.ofReal (D.n W (t,x)) ∂D.area W σ θ c t ∂W.dt := by
  have hn := (D.n_continuous W).measurable.ennreal_ofReal
  let G (t : ℝ) : ℝ≥0∞ :=
    ∫⁻ q, F q * ENNReal.ofReal (D.n W q) ∂(D.null W σ θ).sectionMeasure t c
  refine (lintegral_map hF measurable_subtype_coe).trans ?_
  refine (((D.null W σ θ).nuL_ambient c hF).trans (W.lintegral_dt G).symm).trans ?_
  refine lintegral_congr fun t => ?_
  refine ((D.null W σ θ).lintegral_section t c (hF.mul hn)).trans ?_
  exact (lintegral_map ((hF.mul hn).comp (slice_embedding t).continuous.measurable)
    measurable_subtype_coe).symm

end Data

namespace Face

variable {D : Data S} (H : Face D W) {f : W.J × Space → ℝ}

theorem le : H.window.J.carrier ⊆ W.J.carrier := H.sub

theorem carrier_closed : IsClosed H.carrier :=
  (isClosed_eq (D.w_continuous H.σ H.θ W) continuous_const).inter
    (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_fst))

/-- A face is a Borel set. -/
theorem carrier_measurable : MeasurableSet H.carrier := H.carrier_closed.measurableSet

theorem region_measurable : MeasurableSet H.region :=
  ((isClosed_le (D.w_continuous H.σ H.θ W) continuous_const).inter
    (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_fst))).measurableSet

/-- The phase of the face on its own strip `[r,r'] × ℝ³`. -/
theorem strip : Coarea.NullSetting (V := Space) A (D.metric H.window) H.window.J
    (cutClock H.window.J) (fun _ => Space) slice (D.w H.window H.σ H.θ) := D.null H.window H.σ H.θ

theorem optical : H.null.Optical := (D.phase W H.σ H.θ).optical

theorem strip_optical : H.strip.Optical := (D.phase H.window H.σ H.θ).optical

/-- The face as a subset of its strip, included in the window. -/
def embed : Sheet (D.w H.window H.σ H.θ) H.c → W.J × Space := cut H.le ∘ Subtype.val

/-- On its strip a face is the whole level. -/
theorem range_embed : range H.embed = H.carrier := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.property,p.val.1.property⟩
  · exact fun hq => ⟨⟨(⟨q.1.val,hq.2⟩,q.2),hq.1⟩,rfl⟩

/-- A face is an embedded null hypersurface of its strip, with boundary in the two caps. -/
theorem nullFace : letI := (H.strip.faceAtlas H.c).charted
    Atoms.NullFace A (D.metric H.window) (cutClock H.window.J) H.r H.r'
      (Subtype.val : Sheet (D.w H.window H.σ H.θ) H.c → H.window.J × Space) :=
  H.strip.nullFace H.strip_optical transitions H.lt rfl H.c

/-- The sections of a face are smoothly embedded surfaces with positive induced metric. -/
theorem sections (t : W.J) :
    letI := (H.null.embedded t H.c).charted
    letI := (H.null.embedded t H.c).manifold
    let j := H.null.sectionInclusion t H.c
    range j = {q | q.1.val = t.val ∧ D.w W H.σ H.θ q = H.c} ∧ Topology.IsEmbedding j ∧
      ContMDiff D₂ A ∞ j ∧ (∀ x, Function.Injective (mfderiv D₂ A j x)) ∧
      IsRiemannian D₂ (inducedField D₂ A j (D.metric W)) := by
  letI := (H.null.embedded t H.c).charted
  letI := (H.null.embedded t H.c).manifold
  exact ⟨H.null.section_range t H.c,H.null.section_embedding t H.c,H.null.section_smooth t H.c,
    H.null.section_injective t H.c,H.null.section_metric t H.c⟩

/-- The unit normal of the sections is `σ N_σ` with `N_σ = ∇u_σ/|du_σ|`. -/
theorem N_eq (q : W.J × Space) : H.N q =
    (H.σ.val / Coarea.slope A (D.metric W) (cutClock W.J) (D.phi W H.σ H.θ) q) •
      Coarea.sliceGradient A (D.metric W) (cutClock W.J) (D.phi W H.σ H.θ) q :=
  (D.phase W H.σ H.θ).null_N q

/-- The generator `ℓ = T + σN_σ` is null and future directed with `𝐠(ℓ,T) = -1`, and it is
orthogonal exactly to the tangent space of the level. -/
theorem generator (q : W.J × Space) :
    H.L q = normal A (D.metric W) (cutClock W.J) q + H.N q ∧ D.metric W q (H.L q) (H.L q) = 0 ∧
      D.metric W q (H.L q) (normal A (D.metric W) (cutClock W.J) q) = -1 ∧
      (D.setting W).orientation.future q (normal A (D.metric W) (cutClock W.J) q) ∧
      0 < mvfderiv A (cutClock W.J) q (H.L q) ∧
      ∀ v, D.metric W q (H.L q) v = 0 ↔ mvfderiv A (D.w W H.σ H.θ) q v = 0 := by
  refine ⟨rfl,H.null.L_null q,H.null.L_T q,?_,?_,H.null.L_perp_iff H.optical q⟩
  · rw [← (D.setting W).e_zero]
    exact (D.setting W).future q
  · exact (inv_pos.mpr (D.n_pos W q)).trans_eq (H.null.L_time q).symm

/-- The generator of the embedded face is the field ℓ. -/
theorem generator_face (p : Sheet (D.w H.window H.σ H.θ) H.c) :
    letI := (H.strip.faceAtlas H.c).charted
    mfderiv A A (cut H.le) p.val (H.nullFace.L p) = H.L (H.embed p) := by
  letI := (H.strip.faceAtlas H.c).charted
  exact (congrArg (mfderiv A A (cut H.le) p.val) (H.strip.nullFace_L H.strip_optical transitions
    H.lt rfl H.c p)).trans (D.generator_cut H.le H.σ H.θ p.val)

/-- The face measure is the restriction of the level measure to `[r,r']`. -/
theorem measure_eq : H.measure =
    (D.level W H.σ H.θ H.c).restrict {q | q.1.val ∈ Icc H.r H.r'} := rfl

/-- The measure of the embedded null hypersurface is the measure of the face. -/
theorem measure_face :
    letI := (H.strip.faceAtlas H.c).charted
    letI := (H.strip.faceAtlas H.c).manifold
    letI := Coarea.sheet_countable (D.w H.window H.σ H.θ) H.c
    H.nullFace.faceMeasure.map H.embed = H.measure := by
  letI := (H.strip.faceAtlas H.c).charted
  letI := (H.strip.faceAtlas H.c).manifold
  letI := Coarea.sheet_countable (D.w H.window H.σ H.θ) H.c
  have hm := H.strip.nullFace_measure H.strip_optical transitions H.lt rfl H.c
  refine (congrArg (Measure.map H.embed) hm).trans ?_
  exact (Measure.map_map (cut_measurableEmbedding H.le).measurable
    measurable_subtype_coe).symm.trans (D.level_cut H.le H.σ H.θ H.c)

/-- The measure of a face is `n dt dA_t` with the induced areas of the sections. -/
theorem lintegral_measure {F : W.J × Space → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂H.measure) = ∫⁻ t in {t : W.J | t.val ∈ Icc H.r H.r'},
      ∫⁻ x, F (t,x) * ENNReal.ofReal (D.n W (t,x)) ∂D.area W H.σ H.θ H.c t ∂W.dt := by
  have hs := time_measurable W.J (measurableSet_Icc (a := H.r) (b := H.r'))
  have hs' : MeasurableSet {t : W.J | t.val ∈ Icc H.r H.r'} :=
    measurable_subtype_coe measurableSet_Icc
  rw [H.measure_eq,← lintegral_indicator hs,← lintegral_indicator hs',
    D.lintegral_level H.σ H.θ H.c (hF.indicator hs)]
  refine lintegral_congr fun t => ?_
  by_cases ht : t.val ∈ Icc H.r H.r'
  · rw [indicator_of_mem (show t ∈ {t : W.J | t.val ∈ Icc H.r H.r'} from ht)]
    refine lintegral_congr fun x => ?_
    rw [indicator_of_mem (show (t,x) ∈ {q : W.J × Space | q.1.val ∈ Icc H.r H.r'} from ht)]
  · rw [indicator_of_notMem (show t ∉ {t : W.J | t.val ∈ Icc H.r H.r'} from ht)]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    rw [indicator_of_notMem (show (t,x) ∉ {q : W.J × Space | q.1.val ∈ Icc H.r H.r'} from ht),
      zero_mul]

/-- The measure is carried by the face. -/
theorem measure_mem : ∀ᵐ q ∂H.measure, q ∈ H.carrier := by
  filter_upwards [ae_restrict_of_ae (D.level_mem H.σ H.θ H.c),
    ae_restrict_mem (time_measurable W.J (measurableSet_Icc (a := H.r) (b := H.r')))] with q h₁ h₂
  exact ⟨h₁,h₂⟩

/-- Single time sections are null for the face measure, also when their area is infinite. -/
theorem measure_time (s : ℝ) : H.measure {q | q.1.val = s} = 0 :=
  le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (D.level_time H.σ H.θ H.c s)) zero_le

/-- `|∇_P f|` is the length of the gradient of `f` on the section, in its induced metric. -/
theorem screen_face (hf : SmoothScalar A f) (p : Sheet (D.w H.window H.σ H.θ) H.c) :
    letI := (H.strip.faceAtlas H.c).charted
    letI := (H.strip.faceAtlas H.c).manifold
    H.nullFace.sectionGradient (f ∘ H.embed) p = H.screen f (H.embed p) := by
  letI := (H.strip.faceAtlas H.c).charted
  letI := (H.strip.faceAtlas H.c).manifold
  exact (H.strip.nullFace_gradient H.strip_optical transitions H.lt rfl
    ((cut_etale H.le).scalar hf) H.c p).trans (D.screen_cut H.le H.σ H.θ hf p.val)

/-- `ℓ f` is the derivative of the restriction of `f` to the face along its generator. -/
theorem ray_face (hf : SmoothScalar A f) (p : Sheet (D.w H.window H.σ H.θ) H.c) :
    letI := (H.strip.faceAtlas H.c).charted
    letI := (H.strip.faceAtlas H.c).manifold
    H.nullFace.Lf (f ∘ H.embed) p = H.ray f (H.embed p) := by
  letI := (H.strip.faceAtlas H.c).charted
  letI := (H.strip.faceAtlas H.c).manifold
  have hg := (cut_etale H.le).scalar hf
  refine (H.nullFace.generatorArray_apply (u := fun q (_ : Unit) => (f ∘ cut H.le) q)
    (fun _ => hg) p ()).trans ?_
  refine ((cut_etale H.le).deriv hf.mdifferentiable p.val _).trans ?_
  exact congrArg (mvfderiv A f (H.embed p)) (H.generator_face p)

end Face
end Curvature.ProductSlab
