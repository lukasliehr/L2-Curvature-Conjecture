import Curvature.Aggregation.TensorCoarea.Phase
import Curvature.TransportCap.Frame

/-!
# Observer tensors on an optical slab

Lemma `st:fm136-5:tensor-coarea` for covariant complex spacetime tensors of arbitrary rank with the
observer length of Definition `st:fm136-1:optical-slab`. The slab has a Borel orthonormal frame for
the observer metric. The components in this frame identify the tensors at every point isometrically
with a fixed Hermitian space. They commute with the synthesis and turn a jointly Borel tensor field
into a jointly Borel array.
-/

open Bundle Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.TensorCoarea

open Angular (Space Sphere ChartPlane σ)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (space size size_sq observer adapted_frame sectionArea face)
open Optical.ClosedData (coords)
open Observer (OrthoFrame)
open Spectral (F value synthesis synthesis_map integrand field sliceField BorelTensors BorelTensor
  BorelSlice norm_le_size observerMap_norm)
open TransportCap (SliceFrame exists_frame)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {D : NormalSlab J E M} {r : ℕ} [MeasurableSpace M] [MeasurableSpace E]

/-- The observer frame `T, e₁, e₂, e₃` of an orthonormal slice frame. -/
def frameVec (e : SliceFrame D) (p : ℝ × M) : Fin 4 → ℝ × E :=
  Fin.cons (D.T p) fun i => ((0:ℝ),e.basis p i)

/-- The components of a complex covariant tensor in the observer frame. -/
def frameMap (e : SliceFrame D) (p : ℝ × M) :
    ((ℝ × E) [×r]→L[ℝ] ℂ) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin 4) where
  toFun T := WithLp.toLp 2 fun I => T fun i => frameVec e p (I i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I =>
    (value fun i => frameVec e p (I i)).continuous)

/-- The length of the components is the observer length. -/
theorem frameMap_norm (e : SliceFrame D) {p : ℝ × M} (hp : p.1 ∈ J.carrier)
    (T : (ℝ × E) [×r]→L[ℝ] ℂ) : ‖frameMap e p T‖ = size D p T := by
  obtain ⟨b,h0,hs,hb⟩ := adapted_frame D hp (e.ortho p hp)
  have h1 : frameVec e p = b := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h0.symm
    · exact (hs i).symm
  refine (sq_eq_sq₀ (norm_nonneg _) (Optical.PhaseSlab.size_nonneg D _)).mp ?_
  rw [size_sq D hp hb,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  change ‖T fun i => frameVec e p (I i)‖^2 = _
  rw [h1]

section Borel

variable [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [BorelSpace E]
    {Y : Type*} [MeasurableSpace Y]

omit [SecondCountableTopology M] [BorelSpace E] in
/-- In a chart the frame has Borel components. -/
theorem frameVec_borel (e : SliceFrame D) {χ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (i : Fin 4) :
    Measurable fun p : ↥(J.carrier ×ˢ χ.source) => frame χ p.val (frameVec e p i) := by
  have h1 (p : ↥(J.carrier ×ˢ χ.source)) (X : ℝ × E) : frame χ p.val X =
      (X.1,(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) χ p.val.2 : E →L[ℝ] E) X.2) := rfl
  refine Fin.cases ?_ (fun i => ?_) i
  · have h2 : Measurable fun p : ↥(J.carrier ×ˢ χ.source) => D.n p := by
      have h3 := (Optical.PhaseSlab.smooth_continuousOn D.smooth_lapse).restrict.measurable
      have h4 : Measurable fun p : ↥(J.carrier ×ˢ χ.source) =>
        (⟨p.val,p.2.1,mem_univ _⟩ : ↥(space J M)) := measurable_subtype_coe.subtype_mk
      exact h3.comp h4
    refine (congrArg Measurable (funext fun p => ?_)).mpr
      (h2.inv.prodMk (measurable_const (a := (0:E))))
    exact (h1 p _).trans (Prod.ext rfl (map_zero _))
  · refine (congrArg Measurable (funext fun p => ?_)).mpr
      ((measurable_const (a := (0:ℝ))).prodMk (e.borel i χ hχ))
    exact h1 p _

/-- The components of a jointly Borel tensor field are jointly Borel. -/
theorem frameMap_borel (e : SliceFrame D) {a : ℝ × M → Y → (ℝ × E) [×r]→L[ℝ] ℂ}
    (ha : BorelTensors J a) :
    Measurable fun z : ↥(space J M) × Y => frameMap e z.1 (a z.1 z.2) := by
  letI := FiniteDimensional.proper_real E
  obtain ⟨S,hS,hc⟩ := TopologicalSpace.countable_cover_nhds
    fun x : M => (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  haveI := hS.to_subtype
  refine Hilbert.Sections.measurable_cover
    (fun y : S => {z : ↥(space J M) × Y | z.1.1.2 ∈ (chartAt E y.1).source}) (fun y =>
      (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
        (chartAt E y.1).open_source.measurableSet) (fun z => ?_) fun y => ?_
  · obtain ⟨y,hy,hz⟩ := mem_iUnion₂.mp (hc.symm ▸ mem_univ z.1.1.2 : z.1.1.2 ∈ ⋃ y ∈ S, _)
    exact ⟨⟨y,hy⟩,hz⟩
  · let χ := chartAt E y.1
    have hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas _
    let f (z : ↥(J.carrier ×ˢ χ.source) × Y) : (ℝ × E) [×r]→L[ℝ] ℂ :=
      (a z.1 z.2).compContinuousLinearMap fun _ => (frame χ z.1.val).inverse
    have hf : StronglyMeasurable f := Spectral.tensor_measurable fun v => ha χ hχ v
    have hq (I : Fin r → Fin 4) : Measurable fun z : ↥(J.carrier ×ˢ χ.source) × Y =>
        a z.1 z.2 fun i => frameVec e z.1 (I i) := by
      have h1 : Measurable fun z : ↥(J.carrier ×ˢ χ.source) × Y =>
          fun i => frame χ z.1.val (frameVec e z.1 (I i)) :=
        measurable_pi_lambda _ fun i => (frameVec_borel e hχ (I i)).comp measurable_fst
      have h2 : Continuous fun q : ((ℝ × E) [×r]→L[ℝ] ℂ) × (Fin r → ℝ × E) => q.1 q.2 :=
        continuous_eval
      have h3 := (h2.comp_stronglyMeasurable (hf.prodMk h1.stronglyMeasurable)).measurable
      refine (congrArg Measurable (funext fun z => ?_)).mpr h3
      refine congrArg (a z.1 z.2) (funext fun i => ?_)
      obtain ⟨T,hT⟩ := frame_injective (p := z.1.val) hχ z.1.2.2
      change _ = (frame χ z.1.val).inverse (frame χ z.1.val _)
      rw [← hT,ContinuousLinearMap.inverse_equiv]
      exact (T.symm_apply_apply _).symm
    have h4 : Measurable fun z : {z : ↥(space J M) × Y | z.1.1.2 ∈ χ.source} =>
        ((⟨z.1.1.1,z.1.1.2.1,z.2⟩,z.1.2) : ↥(J.carrier ×ˢ χ.source) × Y) :=
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)).subtype_mk.prodMk
        (measurable_snd.comp measurable_subtype_coe)
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun I => (hq I).comp h4)

end Borel

variable {A : Set Sphere} {a : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℂ} {g : Space → ℂ} {t : ℝ}

variable (D) in
/-- A jointly Borel section over the slab times `A` of the covariant complex tensors of rank `r`,
bounded in the angle at every point in the observer length. -/
structure TensorSection (A : Set Sphere) (a : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℂ) : Prop where
  borel : BorelTensors J fun p (θ : A) => a p θ
  bounded : ∀ t ∈ J.carrier, ∀ x, ∃ C, ∀ θ ∈ A, size D (t,x) (a (t,x) θ) ≤ C

variable [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [BorelSpace E]
    (P : PositivePhase D ChartPlane (univ : Set Sphere))

namespace TensorSection

variable (ha : TensorSection D A a)
include ha

/-- The components in the observer frame. -/
theorem fixed (e : SliceFrame D) :
    LevelSlab.FixedSection J.carrier A fun p θ => frameMap e p (a p θ) where
  borel := frameMap_borel e ha.borel
  bounded t ht x := by
    obtain ⟨C,hC⟩ := ha.bounded t ht x
    exact ⟨C,fun θ hθ => (frameMap_norm e (p := (t,x)) ht _).trans_le (hC θ hθ)⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The frequency integral converges absolutely at every point of the slab. -/
theorem integrable (hA : MeasurableSet A) (d : Moment A g) (ht : t ∈ J.carrier) (x : M) :
    Integrable (integrand (fun θ => P.u (t,x,θ)) (a (t,x)) g) volume := by
  have h1 : StronglyMeasurable (A.indicator (a (t,x))) := by
    refine Spectral.tensor_measurable fun v => ?_
    have h2 : StronglyMeasurable fun θ : A => a (t,x) θ := ha.borel.fibre (p := (t,x)) ht
    have h3 : Measurable (A.indicator fun θ => a (t,x) θ v) := indicator_borel hA
      ((value v).continuous.comp_stronglyMeasurable h2).measurable
    refine (congrArg Measurable (funext fun θ => ?_)).mpr h3
    by_cases hθ : θ ∈ A
    · rw [indicator_of_mem hθ,indicator_of_mem hθ]
    · rw [indicator_of_notMem hθ,indicator_of_notMem hθ]
      rfl
  have h2 : ∃ C, ∀ θ ∈ A, ‖a (t,x) θ‖ ≤ C := by
    obtain ⟨C,hC⟩ := ha.bounded t ht x
    obtain ⟨c,hc,h3⟩ := norm_le_size (D := D) (r := r) (t,x)
    refine ⟨c * C,fun θ hθ => (h3 _).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
    exact (observerMap_norm (p := (t,x)) ht _).trans_le (hC θ hθ)
  have h3 : Measurable fun θ : Sphere => P.u (t,x,θ) :=
    (Optical.PhaseSlab.phase_borel P).of_uncurry_left
      (x := (⟨(t,x),ht,mem_univ _⟩ : ↥(space J M)))
  exact d.integrable h3 h1 h2

omit [BorelSpace E] in
/-- The components of the synthesis are the syntheses of the components. -/
theorem frame_field (e : SliceFrame D) (hA : MeasurableSet A) (d : Moment A g)
    (ht : t ∈ J.carrier) (x : M) : frameMap e (t,x) (field P a g (t,x)) =
      synthesis ((ofPhase P).phase (t,x)) (fun θ => frameMap e (t,x) (a (t,x) θ)) g :=
  synthesis_map (frameMap e (t,x)) (ha.integrable P hA d ht x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The synthesis is a Borel section over the slab. -/
theorem field_borel (hA : MeasurableSet A) (d : Moment A g) : BorelTensor J (field P a g) :=
  fun χ hχ v => by
    have h1 : Measurable (Function.uncurry fun (p : ↥(J.carrier ×ˢ χ.source)) =>
        A.indicator fun θ => a p θ fun i => (frame χ p.val).inverse (v i)) :=
      extend_borel hA (f := fun (p : ↥(J.carrier ×ˢ χ.source)) θ =>
        a p θ fun i => (frame χ p.val).inverse (v i)) (ha.borel χ hχ v)
    have h2 := (Spectral.synthesis_borel (Spectral.chart_phase P χ)
      (a := fun (p : ↥(J.carrier ×ˢ χ.source)) =>
        A.indicator fun θ => a p θ fun i => (frame χ p.val).inverse (v i))
      h1.stronglyMeasurable d.borel).measurable
    refine (congrArg Measurable (funext fun p => ?_)).mpr h2
    rw [d.synthesis_indicator]
    exact synthesis_map (value _) (ha.integrable P hA d (t := p.val.1) p.2.1 p.val.2)

end TensorSection

omit [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] in
/-- The observer length of a tensor amplitude. -/
def sizes (D : NormalSlab J E M) (a : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℂ) (p : ℝ × M)
    (θ : Sphere) : ℝ≥0∞ := ENNReal.ofReal (size D p (a p θ))

omit [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [BorelSpace E] in
theorem sizes_eq (e : SliceFrame D) {p : ℝ × M} (hp : p.1 ∈ J.carrier) (θ : Sphere) :
    ‖frameMap e p (a p θ)‖ₑ = sizes D a p θ := by
  rw [sizes,← ofReal_norm,frameMap_norm e hp]

/-- The angular square of a tensor amplitude in the observer length. -/
def sizeSquare (A : Set Sphere) (g : Space → ℂ) (a : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℂ)
    (p : ℝ × M) : ℝ≥0∞ :=
  ∫⁻ θ in A, sizes D a p θ^2 * ‖F g (P.u (p.1,p.2,θ)) θ‖ₑ^2 ∂σ

omit [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] in
/-- The square does not depend on the representative of the datum. -/
theorem sizeSquare_congr (d : Moment A g) {g' : Space → ℂ} (hg : Measurable g')
    (he : g =ᵐ[volume] g') (p : ℝ × M) : sizeSquare P A g a p = sizeSquare P A g' a p := by
  have h := angularSquare_congr (φ := fun p θ => P.u (p.1,p.2,θ)) (ρ := sizes D a) d hg he p
  exact h

omit [BorelSpace M] [SecondCountableTopology M] [BorelSpace E] in
theorem square_frame (e : SliceFrame D) {p : ℝ × M} (hp : p.1 ∈ J.carrier) :
    (ofPhase P).square A g (fun p θ => ‖frameMap e p (a p θ)‖ₑ) p = sizeSquare P A g a p := by
  refine lintegral_congr fun θ => ?_
  exact congrArg (fun s : ℝ≥0∞ => s^2 * ‖F g (P.u (p.1,p.2,θ)) θ‖ₑ^2) (sizes_eq e hp θ)

/-- Lemma `st:fm136-5:tensor-coarea` for covariant observer tensors on an optical slab, with the
measures of the slab and with the areas of the sections and of the faces. -/
theorem observer_coarea (hA : MeasurableSet A) (d : Moment A g) (ha : TensorSection D A a) {β : ℝ}
    (hn : ∀ t ∈ J.carrier, ∀ x, D.n (t,x) ≤ 1)
    (hb : ∀ t ∈ J.carrier, ∀ x, ∀ θ, P.b (t,x) θ ≤ β) :
    let L (p : ℝ × M) : ℝ≥0∞ := ENNReal.ofReal (size D p (field P a g p))
    let R : ℝ × M → ℝ≥0∞ := sizeSquare P A g a
    let S (t : ℝ) : ℝ≥0∞ :=
      ⨆ v : ℝ, ⨆ θ ∈ A, eLpNorm (fun x => sizes D a (t,x) θ) 2 (sectionArea P t v θ)
    let G : ℝ≥0∞ := ⨆ v : ℝ, ⨆ θ ∈ A, eLpNorm (fun p => sizes D a p θ) 2 (face P v θ)
    (∀ t ∈ J.carrier, ∀ x,
      Integrable (integrand (fun θ => P.u (t,x,θ)) (a (t,x)) g) volume) ∧
    (∀ g', Measurable g' → g =ᵐ[volume] g' → ∀ p, field P a g p = field P a g' p ∧
      R p = sizeSquare P A g' a p) ∧
    (BorelTensor J (field P a g) ∧ ∀ t ∈ J.carrier, BorelSlice t (sliceField P a t g)) ∧
    ((Measurable fun p : ↥(space J M) => R p) ∧ ∀ t ∈ J.carrier, Measurable fun x => R (t,x)) ∧
    (∀ t ∈ J.carrier, ∀ x, L (t,x)^2 ≤ σ A * R (t,x)) ∧
    (∀ t ∈ J.carrier,
      ∫⁻ x, L (t,x)^2 ∂Optical.PhaseSlab.sliceVolume D t ≤
        σ A * ∫⁻ x, R (t,x) ∂Optical.PhaseSlab.sliceVolume D t ∧
      ∫⁻ x, R (t,x) ∂Optical.PhaseSlab.sliceVolume D t ≤
        ENNReal.ofReal (2*π) * (ENNReal.ofReal β * S t^2) * moment g^2) ∧
    (∫⁻ p, L p^2 ∂Optical.PhaseSlab.flatVolume D ≤
        σ A * ∫⁻ p, R p ∂Optical.PhaseSlab.flatVolume D ∧
      ∫⁻ p, R p ∂Optical.PhaseSlab.flatVolume D ≤
        ENNReal.ofReal (2*π) * (ENNReal.ofReal β * G^2) * moment g^2) ∧
    (∫⁻ p, L p^2 ∂Optical.PhaseSlab.slabVolume D ≤
        σ A * ∫⁻ p, R p ∂Optical.PhaseSlab.slabVolume D ∧
      ∫⁻ p, R p ∂Optical.PhaseSlab.slabVolume D ≤
        ENNReal.ofReal (2*π) * ((ofPhase P).factor A * G^2) * moment g^2) ∧
    (ofPhase P).factor A ≤ ENNReal.ofReal β := by
  intro L R S G
  obtain ⟨e⟩ := exists_frame D
  have hb' : ∀ t ∈ J.carrier, ∀ x, ∀ θ, (ofPhase P).b (t,x) θ ≤ β :=
    fun t ht x θ => (ofPhase_b P ht x).trans_le (hb t ht x θ)
  have hJ := ha.fixed e
  obtain ⟨-,-,-,⟨hR,hR'⟩,h1,h2,h3,h4,h5⟩ := (ofPhase P).fixed_coarea hA d hJ
    (fun t ht x => ⟨D.positive t ht x,hn t ht x⟩) hb'
  have hs {p : ℝ × M} (hp : p.1 ∈ J.carrier) :
      (ofPhase P).square A g (fun p θ => ‖frameMap e p (a p θ)‖ₑ) p = R p := square_frame P e hp
  have hL {p : ℝ × M} (hp : p.1 ∈ J.carrier) : ‖synthesis ((ofPhase P).phase p)
      (fun θ => frameMap e p (a p θ)) g‖ₑ = L p := by
    rw [← ha.frame_field P e hA d (t := p.1) hp p.2,← ofReal_norm,frameMap_norm e hp]
  have hS {t : ℝ} (ht : t ∈ J.carrier) :
      (ofPhase P).sectionNorm A (fun p θ => ‖frameMap e p (a p θ)‖ₑ) t = S t := by
    rw [ofPhase_sectionNorm]
    exact iSup_congr fun v => iSup_congr fun θ => iSup_congr fun _ =>
      congrArg (fun f => eLpNorm f 2 _) (funext fun x => sizes_eq e (p := (t,x)) ht θ)
  have hG : (ofPhase P).faceNorm A (fun p θ => ‖frameMap e p (a p θ)‖ₑ) = G := by
    rw [ofPhase_faceNorm P (hJ.length_borel (ofPhase P) hA)]
    refine iSup_congr fun v => iSup_congr fun θ => iSup_congr fun _ => eLpNorm_congr_ae ?_
    filter_upwards [Optical.PhaseSlab.face_ae P (mem_univ θ) v] with p hp
    exact sizes_eq e hp.1 θ
  have hF : BorelTensor J (field P a g) := ha.field_borel P hA d
  have h0 := (ofPhase P).flat_ae
  have h0' := (ofPhase P).spacetime_ae
  rw [ofPhase_flat] at h0 h3
  rw [ofPhase_slab] at h0' h4
  refine ⟨fun t ht x => ha.integrable P hA d ht x,fun g' hg he p =>
    ⟨Moment.synthesis_class _ _ he,sizeSquare_congr P d hg he p⟩,⟨hF,fun t ht => hF.slice ht⟩,
    ⟨?_,fun t ht => ?_⟩,fun t ht x => ?_,fun t ht => ?_,?_,?_,h5⟩
  · exact (congrArg Measurable (funext fun p : ↥(space J M) => hs p.2.1)).mp hR
  · exact (congrArg Measurable (funext fun x => hs (p := (t,x)) ht)).mp (hR' t ht)
  · have h := h1 t ht x
    rw [hs (p := (t,x)) ht,hL (p := (t,x)) ht] at h
    exact h
  · have h := h2 t ht
    simp only [LevelSlab.norm_square,hs (p := (t,_)) ht,hL (p := (t,_)) ht,hS ht] at h
    exact h
  · rw [LevelSlab.norm_square,hG,lintegral_congr_ae (h0.mono fun p hp => hs hp.1),
      lintegral_congr_ae (h0.mono fun p hp => congrArg (·^2) (hL hp.1))] at h3
    exact h3
  · rw [LevelSlab.norm_square,hG,lintegral_congr_ae (h0'.mono fun p hp => hs hp.1),
      lintegral_congr_ae (h0'.mono fun p hp => congrArg (·^2) (hL hp.1))] at h4
    exact h4

end Curvature.Aggregation.TensorCoarea
