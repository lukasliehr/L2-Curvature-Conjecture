import Curvature.LowReference.Prefix.RemainderNorms
import Curvature.ProductSlab.ScreenBound
import Curvature.Recovery.Datum.FaceSections
import Curvature.Recovery.Datum.Trace
import Curvature.Strategy.Provisional.Data
import Curvature.Strategy.Provisional.JointPhase

/-!
# Section derivatives on the faces of a signed product

For `st:fd180-2:screens`. On a face of the wave product the section derivative of `Tf` is bounded
by the face norms of `df` and by the fourth norms of the coefficients and of the first derivatives,
which follow from slice norms of the entries. No compact support is assumed. The levels `u_σ = v` of
a pair of signed phases are faces of the wave product with the same measure and the same section
derivatives, and the critical trace estimate of a fixed phase holds in the leaf norms of an array.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery

open Coarea (NullSetting)
open DivCurl (arrayNorm)

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M] {g : BilinearField I M}
  {J : Time.Domain} {t u : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
  [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} (C : Connection.Setting I g t)
  (h : NullSetting (V := V) I g J t P j u)

include C in
/-- The section derivative of a finite linear combination of smooth scalars. -/
theorem angularLength_sum {n : Type*} [Fintype n] (c : n → ℝ) {f : n → M → ℝ}
    (hf : ∀ k, SmoothScalar I (f k)) (p : M) :
    h.angularLength (∑ k, c k • f k) p ≤ ∑ k, |c k| * h.angularLength (f k) p := by
  have he (f : M → ℝ) : h.angularLength f p = arrayNorm (screenArray C h (single f) p) := by
    rw [← screen_length C h]
    exact ((single_length (h.angularLength f) p).trans (abs_of_nonneg (Real.sqrt_nonneg _))).symm
  have hs : screenArray C h (single (∑ k, c k • f k)) p =
      ∑ k, c k • screenArray C h (single (f k)) p := by
    funext a
    rw [Finset.sum_apply]
    exact screenArray_sum C h c hf p a
  rw [he,hs]
  simp only [he]
  refine (Finset.le_sum_of_subadditive (arrayNorm (I := Fin 3 × Unit)) ?_ DivCurl.arrayNorm_add _
    _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  · simp [arrayNorm]
  · exact Optical.Lapse.arrayNorm_smul _ _

end Curvature.Recovery

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {W : Window S} {b K : ℝ} {f : W.J × Space → ℝ}

/-- The section derivative of `Tf` on a face, for a smooth scalar with the slice norms of the
entries of `df` and `Tf` bounded by `U`. -/
theorem Face.time_screen (H : Face D W) (hD : D.Sections W K) (hn : ∀ q, D.n W q ≤ 1)
    (hK : 1 ≤ K) (hc : D.Coefficients W b) (hf : SmoothScalar A f) {U : ℝ≥0∞} (hU : U ≠ ⊤)
    (h₆ : ∀ i t, D.norm W 6 (fun q => (D.setting W).d f q i) t ≤ U)
    (h₂ : ∀ i t, D.norm W 2 (gradLen (D.setting W) fun q => (D.setting W).d f q i) t ≤ U)
    (k₆ : ∀ t, D.norm W 6 ((D.setting W).T f) t ≤ U)
    (k₂ : ∀ t, D.norm W 2 (gradLen (D.setting W) ((D.setting W).T f)) t ≤ U) :
    H.norm 2 (H.screen ((D.setting W).T f)) ≤
      H.derivNorm f + ENNReal.ofReal (30 * K ^ 2 * b) * U := by
  have hb := hc.nonneg
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have h₁ : H.norm 4 (gradLen (D.setting W) f) ≤
      ENNReal.ofReal (7/4) * (ENNReal.ofReal K * U) := by
    refine H.array_four (u := fun i q => (D.setting W).d f q i)
      (fun i => scalar_continuous (smooth_d _ hf i)) Finset.univ (fun i _ =>
        H.component_four hD hn hK (smooth_d _ hf i) hU (h₆ i) (h₂ i))
        (fun i hi => absurd (Finset.mem_univ i) hi) (by norm_num) ?_
    rw [Finset.card_univ,Fintype.card_fin]
    norm_num
  have h₂ : H.norm 4 (timeLen (D.setting W) f) ≤ ENNReal.ofReal K * U :=
    (eLpNorm_norm (μ := H.measure) ((D.setting W).T f)).trans_le
      (H.component_four hD hn hK (smooth_T _ hf) hU k₆ k₂)
  have h₃ := H.spatial_four hD hn hK hc
  have h₄ := H.temporal_four hD hn hK hc
  have cA := spatialLen_continuous (D.setting W)
  have c₀ := temporalLen_continuous (D.setting W)
  have ca := lapseLen_continuous (D.setting W)
  have cg := gradLen_continuous (D.setting W) hf
  have cT := timeLen_continuous (D.setting W) hf
  have cs := H.screenArray_continuous hf
  have cr := H.rayArray_continuous hf
  have h24 : (2:ℝ≥0∞)⁻¹ = 4⁻¹ + 4⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    norm_num [ENNReal.toReal_add]
  have e₁ : H.norm 2 (fun q => lapseLen (D.setting W) q * timeLen (D.setting W) f q) ≤
      ENNReal.ofReal (49/20 * K ^ 2 * b) * U := by
    refine (Background.holder h24 ca.aestronglyMeasurable cT.aestronglyMeasurable).trans ?_
    have h₅ : H.norm 4 (lapseLen (D.setting W)) ≤ H.norm 4 (temporalLen (D.setting W)) :=
      eLpNorm_mono_real fun q => by
        rw [Real.norm_of_nonneg (show 0 ≤ lapseLen (D.setting W) q from Real.sqrt_nonneg _)]
        exact lapse_length_le _ _
    refine (mul_le_mul' (h₅.trans h₄) h₂).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow hK₀]
    ring
  have e₂ : H.norm 2 (fun q => (3 * spatialLen (D.setting W) q + temporalLen (D.setting W) q) *
      gradLen (D.setting W) f q) ≤ ENNReal.ofReal (266/10 * K ^ 2 * b) * U := by
    refine (Background.holder h24 ((cA.const_mul 3).add c₀).aestronglyMeasurable
      cg.aestronglyMeasurable).trans ?_
    have h₅ : H.norm 4 (fun q => 3 * spatialLen (D.setting W) q + temporalLen (D.setting W) q) ≤
        3 * H.norm 4 (spatialLen (D.setting W)) + H.norm 4 (temporalLen (D.setting W)) := by
      refine (eLpNorm_add_le (cA.const_mul 3).aestronglyMeasurable c₀.aestronglyMeasurable
        (by norm_num)).trans (add_le_add_left (le_of_eq ?_) _)
      exact (eLpNorm_const_smul (3:ℝ) _ _ _).trans
        (congrArg (· * _) ((Real.enorm_of_nonneg (by norm_num)).trans (by norm_num)))
    refine (mul_le_mul' (h₅.trans (add_le_add (mul_le_mul_right h₃ _) h₄)) h₁).trans_eq ?_
    have h₆ : 3 * (ENNReal.ofReal (17/4) * (ENNReal.ofReal K * ENNReal.ofReal b)) +
        ENNReal.ofReal (49/20) * (ENNReal.ofReal K * ENNReal.ofReal b) =
        ENNReal.ofReal (152/10) * (ENNReal.ofReal K * ENNReal.ofReal b) := by
      rw [← mul_assoc,← add_mul,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have h₇ : ENNReal.ofReal (266/10) = ENNReal.ofReal (152/10) * ENNReal.ofReal (7/4) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [h₆,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),h₇,
      ENNReal.ofReal_pow hK₀]
    ring
  have h₀ : H.norm 2 (fun q => H.rayArray f q + H.screenArray f q) ≤ H.derivNorm f := by
    refine (eLpNorm_add_le cr.aestronglyMeasurable cs.aestronglyMeasurable one_le_two).trans ?_
    rw [Face.derivNorm,H.herm_screen_real,H.herm_ray_real,add_comm]
    exact le_rfl
  refine (eLpNorm_mono_real fun q => ?_).trans ((eLpNorm_add_le ((cr.add cs).add
    (ca.mul cT)).aestronglyMeasurable (((cA.const_mul 3).add c₀).mul cg).aestronglyMeasurable
    one_le_two).trans ((add_le_add ((eLpNorm_add_le (cr.add cs).aestronglyMeasurable
      (ca.mul cT).aestronglyMeasurable one_le_two).trans (add_le_add h₀ e₁)) e₂).trans ?_))
  · rw [Real.norm_of_nonneg (H.screen_nonneg q _)]
    exact H.screen_normal hf q
  · rw [add_assoc,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
    nlinarith [mul_nonneg (sq_nonneg K) hb]

/-- The norm of the section derivative of a finite linear combination on a face. -/
theorem Face.screen_sum (H : Face D W) {n : Type*} [Fintype n] (c : n → ℝ)
    {f : n → W.J × Space → ℝ} (hf : ∀ k, SmoothScalar A (f k)) :
    H.norm 2 (H.screen (∑ k, c k • f k)) ≤
      ∑ k, ENNReal.ofReal |c k| * H.norm 2 (H.screen (f k)) := by
  have hc (k : n) : Continuous (H.screen (f k)) := H.screen_continuous (hf k)
  refine (Recovery.extended_sum one_le_two (a := fun k q => |c k| * H.screen (f k) q)
    (fun k => ((hc k).const_mul _).aestronglyMeasurable) (.of_forall fun q => ?_)).trans
      (Finset.sum_le_sum fun k _ => le_of_eq ?_)
  · rw [Real.norm_of_nonneg (H.screen_nonneg q _)]
    exact Recovery.angularLength_sum (D.setting W) H.null c hf q
  · refine (eLpNorm_const_smul |c k| _ _ _).trans (congrArg (· * _) ?_)
    exact Real.enorm_of_nonneg (abs_nonneg _)

end Curvature.ProductSlab

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Bel (ChartPoint)
open Connection (Setting)
open DivCurl (arrayNorm)
open Harmonic (volumeMeasure)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (len)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Recovery (SmoothArray frameGrad phaseFace phaseLeaves phase_sup traceNumber)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S d K : ℝ}

namespace PhasePair

variable {B : Framed S} (Q : PhasePair B) (σ : Sign) (θ : Sphere) {ι : Type*} [Fintype ι]

/-- The length `|∇_P F|` of the gradients of the entries of an array along the sections of the
levels of `u_σ(·,θ)`. -/
def screen (F : ι → ChartPoint → ℝ) (q : B.times × Space) : ℝ :=
  arrayNorm fun i => (Q.signed σ θ).null.angularLength (F i ∘ incl) q

variable {Q σ θ} {F : ι → ChartPoint → ℝ}

/-- The supremum of the slice norms in the setting of a fixed phase. -/
theorem leaves_sup (h : Q.Fixed σ K) (hs : Icc 0 S ⊆ B.times.carrier) {z a : ℝ≥0∞}
    (H : ∀ t ∈ Icc 0 S, B.leafSize t z F ≤ a) :
    (phaseLeaves h hs).sup z (fun q i => F i (incl q)) ≤ a := by
  refine iSup_le fun t => ?_
  refine le_trans (le_of_eq ?_) (H t.val t.property)
  have hm : inducedField 𝓘(ℝ,Space) A (slice (⟨t.val,hs t.property⟩ : B.times)) B.field =
      B.leafMetric t.val := by
    funext x
    exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
      B.slice_metric ⟨t.val,hs t.property⟩ x v w
  have hv {g g' : BilinearField 𝓘(ℝ,Space) Space} (hg : IsRiemannian 𝓘(ℝ,Space) g)
      (hg' : IsRiemannian 𝓘(ℝ,Space) g') (he : g = g') : volumeMeasure hg = volumeMeasure hg' := by
    subst g'
    rfl
  rw [Optical.Lapse.Fields.leafSize,B.leaf_volume t.property]
  exact congrArg (fun μ => eLpNorm (fun x => len F (t.val,x)) z μ)
    (hv (h.slab.toTemporalSlab.slice_metric ⟨t.val,hs t.property⟩)
      (B.leaf_riemannian t.property) hm)

/-- The critical trace of an array on a face of a fixed phase, by the leaf norms of the array and of
its frame gradient. -/
theorem face_square (h : Q.Fixed σ K) (hm : B.Maximal)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (slab S)) (θ : Sphere) (v : ℝ) {a b : ℝ≥0∞}
    (h₂ : ∀ t ∈ Icc 0 S, B.leafSize t 2 F ≤ a)
    (h₁ : ∀ t ∈ Icc 0 S, B.leafSize t (3/2) (B.d F) ≤ b) :
    eLpNorm (fun q => len F (incl q)) 2 (Q.face σ θ v) ≤
      ENNReal.ofReal (traceNumber K) * (a + b) := by
  let C := Framed.setting hm
  let U (q : B.times × Space) (i : ι) : ℝ := F i (incl q)
  have hU : SmoothArray A U := fun i => Framed.setting_smooth (hF i)
  have hs : Icc 0 S ⊆ B.times.carrier := Subset.rfl
  have hd : frameGrad (fun i => C.e i.succ) U = fun q x => B.d F x (incl q) := by
    rw [Recovery.frameGrad_setting]
    funext q x
    exact Framed.setting_ds q (hF x.2) x.1
  have hc : (1:ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  have hT := Recovery.triad_setting C
  have H := Recovery.phase_square h θ v hs B.length hT hU
  rw [phase_sup h hs B.length hU.continuous (by norm_num),
    phase_sup h hs B.length (Recovery.frameGrad_smooth hT hU).continuous hc,hd] at H
  have hν : phaseFace h θ v 0 S = Q.face σ θ v :=
    Measure.restrict_eq_self_of_ae_mem (.of_forall fun q => q.1.property)
  rw [hν] at H
  exact H.trans (mul_le_mul_right (add_le_add (leaves_sup h hs h₂) (leaves_sup h hs h₁)) _)

end PhasePair

namespace Geometry

variable (G : Geometry S d) (σ : Sign) (θ : Sphere) (v : ℝ)

/-- The setting of the full window of the wave product is the setting of the framed product. -/
theorem labelled_pulled : Recovery.AtomData.Pulled (G.labelled.setting G.labelled.full) G.connection
    (G.labelled.into G.labelled.full) where
  etale := G.labelled.etale G.labelled.full
  metric := rfl
  clock := rfl
  frame := G.labelled.setting_frame G.labelled.full

/-- The nonempty level `u_σ(·,θ) = v` as a face of the wave product over the whole interval. Its
label in the wave product is `-σv`. -/
def levelFace (h : ∃ q : G.times × Space, G.phases.phase σ θ (incl q) = v) :
    ProductSlab.Face G.labelled G.labelled.full :=
  ⟨σ,θ,-σ.val * v,0,S,G.length,Subset.rfl,
    h.imp fun q hq => ⟨congrArg (-σ.val * ·) hq,q.1.property⟩⟩

/-- The measure `n dt dA_t` of the level is the one of the wave product. -/
theorem level_measure : (((G.labelled.null G.labelled.full σ θ).nuL (-σ.val * v)).map
    Subtype.val).map (G.labelled.into G.labelled.full) = G.phases.face σ θ v := by
  have hr (p : G.times × Space) : p ∈ range (G.labelled.into G.labelled.full) := ⟨p,rfl⟩
  refine (G.labelled_pulled.level_map (G.phases.signed σ θ).null
    (G.labelled.null G.labelled.full σ θ) rfl Topology.IsEmbedding.id Subset.rfl
      (fun p _ => hr p) (-σ.val * v)).trans ?_
  exact Measure.restrict_eq_self_of_ae_mem (.of_forall fun p => p.1.property)

/-- The norms on a nonempty level are the norms on its face in the wave product. -/
theorem levelFace_norm (h : ∃ q : G.times × Space, G.phases.phase σ θ (incl q) = v) (z : ℝ≥0∞)
    (f : G.times × Space → ℝ) : eLpNorm f z (G.phases.face σ θ v) =
      (G.levelFace σ θ v h).norm z (f ∘ G.labelled.into G.labelled.full) := by
  have e : MeasurableEmbedding (G.labelled.into G.labelled.full) := MeasurableEmbedding.id
  have hm : (G.levelFace σ θ v h).measure =
      ((G.labelled.null G.labelled.full σ θ).nuL (-σ.val * v)).map Subtype.val :=
    Measure.restrict_eq_self_of_ae_mem (.of_forall fun q => q.1.property)
  refine (congrArg (fun μ => eLpNorm f z μ) (G.level_measure σ θ v).symm).trans ?_
  exact e.eLpNorm_map_measure.trans
    (congrArg (fun μ => eLpNorm (f ∘ G.labelled.into G.labelled.full) z μ) hm.symm)

/-- An empty level has measure zero. -/
theorem level_empty (h : ¬∃ q : G.times × Space, G.phases.phase σ θ (incl q) = v) :
    G.phases.face σ θ v = 0 := by
  refine ae_eq_bot.mp (eventually_false_iff_eq_bot.mp ?_)
  exact ((G.phases.signed σ θ).face_level v).mono fun q hq => h ⟨q,hq⟩

variable {σ θ v}

/-- The section derivative of a smooth scalar on a face of the wave product. -/
theorem levelFace_screen (h : ∃ q : G.times × Space, G.phases.phase σ θ (incl q) = v)
    {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) (q : G.labelled.full.J × Space) :
    (G.levelFace σ θ v h).screen (u ∘ incl) q =
      (G.phases.signed σ θ).null.angularLength (u ∘ incl) (G.labelled.into G.labelled.full q) :=
  G.labelled_pulled.angular_map (G.phases.signed σ θ).null (G.labelled.null G.labelled.full σ θ) rfl
    (Framed.setting_smooth (B := G.toFramed) hu) q

/-- The frame derivatives on the wave product are those of the framed product. -/
theorem labelled_d {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) (i : Fin 3) :
    (fun q => (G.labelled.setting G.labelled.full).d (u ∘ incl) q i) = G.ds u i ∘ incl :=
  funext fun q => (congrFun (G.labelled_pulled.d_map
    (Framed.setting_smooth (B := G.toFramed) hu) q) i).trans
      (Framed.setting_ds (hm := G.maximal) (G.labelled.into G.labelled.full q) hu i)

/-- The normal derivative on the wave product is the one of the framed product. -/
theorem labelled_T {u : ChartPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (slab S)) :
    (G.labelled.setting G.labelled.full).T (u ∘ incl) = G.dT u ∘ incl :=
  funext fun q => (congrFun (G.labelled_pulled.T_map
    (Framed.setting_smooth (B := G.toFramed) hu)) q).trans
      (Framed.setting_dT (hm := G.maximal) (G.labelled.into G.labelled.full q) hu)

/-- The norm of the section derivatives of an array on a level by the norms of its entries. -/
theorem screen_entries {ι : Type*} [Fintype ι] {F : ι → ChartPoint → ℝ}
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (slab S)) {b : ι → ℝ≥0∞}
    (H : ∀ (h : ∃ q : G.times × Space, G.phases.phase σ θ (incl q) = v) (i : ι),
      (G.levelFace σ θ v h).norm 2 ((G.levelFace σ θ v h).screen (F i ∘ incl)) ≤ b i) :
    eLpNorm (G.phases.screen σ θ F) 2 (G.phases.face σ θ v) ≤ ∑ i, b i := by
  by_cases h : ∃ q : G.times × Space, G.phases.phase σ θ (incl q) = v
  · refine (G.levelFace_norm σ θ v h 2 _).trans_le ?_
    refine (Recovery.extended_sum one_le_two
      (a := fun i => (G.levelFace σ θ v h).screen (F i ∘ incl)) (fun i =>
        ((G.levelFace σ θ v h).screen_continuous (G.labelled_pulled.smooth
          (Framed.setting_smooth (B := G.toFramed) (hF i)))).aestronglyMeasurable)
            (.of_forall fun q => ?_)).trans (Finset.sum_le_sum fun i _ => H h i)
    refine (Real.norm_of_nonneg (DivCurl.arrayNorm_nonneg _)).trans_le ?_
    refine (ProductSlab.length_le_sum _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [G.levelFace_screen h (hF i)]
    exact abs_of_nonneg (Real.sqrt_nonneg _)
  · rw [G.level_empty σ θ v h,eLpNorm_measure_zero]
    exact zero_le

end Geometry

end Curvature.Strategy.Provisional
