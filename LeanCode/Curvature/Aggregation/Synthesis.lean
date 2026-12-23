import Curvature.Aggregation.SpectralPoint
import Curvature.Optical.PhaseSlab.CapOperator

/-!
# Synthesis on an optical slab

Definition `st:gp1-s136:spectral`. For a jointly Borel section `a` of a complex tensor bundle over
the slab and the angles, bounded on `K × 𝕊²` for every compact `K`, the synthesis `A_a h` is given
by an absolutely convergent frequency integral and by an absolutely convergent angular integral. It
is a Borel section over the slab and on every slice and depends only on the class of the datum. The
statements are proved for amplitudes in a fixed fibre and for covariant spacetime tensors with their
components in charts and the observer length. Bundles are treated in `SynthesisBundles`.
-/

open Bundle Filter IsManifold Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.Spectral

open Angular (Space Sphere ChartPlane σ)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (space size size_sq size_eq_zero observerBasis observerBasis_ortho
  phase_borel)

/-! ### Tensors at a point -/

section Fibre

variable {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℕ}

/-- The value of a complex covariant tensor on fixed vectors. -/
def value (v : Fin r → G) : (G [×r]→L[ℝ] ℂ) →L[ℂ] ℂ where
  toFun T := T v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => G) ℂ v).continuous

theorem value_apply (v : Fin r → G) (T : G [×r]→L[ℝ] ℂ) : value v T = T v := rfl

/-- A linear map which is injective on the covariant tensors has a continuous left inverse. -/
theorem exists_retraction {ι : Type*} [Fintype ι] (b : Basis ι ℝ G) :
    ∃ S : ((Fin r → ι) → ℂ) →L[ℂ] (G [×r]→L[ℝ] ℂ), ∀ T, S (fun I => T fun i => b (I i)) = T := by
  classical
  let T : (G [×r]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin r → ι) → ℂ) :=
    { toFun := fun F I => F fun i => b (I i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.mpr fun F hF => by
    have h1 : F.toMultilinearMap = 0 := Basis.ext_multilinear (fun _ => b) fun I => congrFun hF I
    exact ContinuousMultilinearMap.toMultilinearMap_injective h1
  obtain ⟨S,hS⟩ := T.exists_leftInverse_of_injective hT
  exact ⟨S.toContinuousLinearMap,fun F => LinearMap.congr_fun hS F⟩

/-- A function with values in the covariant tensors is strongly measurable if all its values on
fixed vectors are measurable. -/
theorem tensor_measurable [FiniteDimensional ℝ G] {f : X → G [×r]→L[ℝ] ℂ}
    (hf : ∀ v, Measurable fun x => f x v) :
    StronglyMeasurable f := by
  obtain ⟨S,hS⟩ := exists_retraction (r := r) (finBasis ℝ G)
  have h2 : f = fun x => S fun I => f x fun i => finBasis ℝ G (I i) :=
    funext fun x => (hS (f x)).symm
  have h3 : Measurable fun x => fun I : Fin r → Fin (finrank ℝ G) =>
      f x fun i => finBasis ℝ G (I i) := measurable_pi_lambda _ fun I => hf _
  rw [h2]
  exact S.continuous.comp_stronglyMeasurable h3.stronglyMeasurable

end Fibre

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} {r : ℕ}

section Observer

variable (D) in
/-- The components of a complex tensor in an orthonormal frame of the observer metric. -/
def observerMap (p : ℝ × M) :
    ((ℝ × E) [×r]→L[ℝ] ℂ) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin 4) where
  toFun F := WithLp.toLp 2 fun I => F fun i => observerBasis D p (I i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I =>
    (value fun i => observerBasis D p (I i)).continuous)

variable {p : ℝ × M} (hp : p.1 ∈ J.carrier)
include hp

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem observerMap_norm (F : (ℝ × E) [×r]→L[ℝ] ℂ) : ‖observerMap D p F‖ = size D p F := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Optical.PhaseSlab.size_nonneg D _)).mp ?_
  rw [size_sq D hp (observerBasis_ortho D hp),EuclideanSpace.norm_sq_eq]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] hp in
/-- At a point the operator norm of a tensor is bounded by its observer length. -/
theorem norm_le_size (p : ℝ × M) : ∃ C, 0 ≤ C ∧ ∀ F : (ℝ × E) [×r]→L[ℝ] ℂ,
    ‖F‖ ≤ C * ‖observerMap D p F‖ := by
  obtain ⟨S,hS⟩ := exists_retraction (r := r) (observerBasis D p)
  let L := S.comp (EuclideanSpace.equiv (Fin r → Fin 4) ℂ).toContinuousLinearMap
  exact ⟨‖L‖,norm_nonneg _,fun F => by
    have h1 : L (observerMap D p F) = F := hS F
    simpa only [h1] using L.le_opNorm (observerMap D p F)⟩

end Observer

/-! ### The synthesis of an amplitude along the phase -/

section Field

variable (P : PositivePhase D ChartPlane (univ : Set Sphere)) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V]

/-- The synthesis `A_a h(x) = ∫ e^{i|ξ|u_{ξ/|ξ|}(x)} a(x,ξ/|ξ|) h(ξ) dξ` at the points of the
slab. -/
def field (a : ℝ × M → Sphere → V) (h : Space → ℂ) (p : ℝ × M) : V :=
  synthesis (fun θ => P.u (p.1,p.2,θ)) (a p) h

/-- The slice restriction `A_a(t)h = (A_a h)|_{Σ_t}`. -/
def sliceField (a : ℝ × M → Sphere → V) (t : ℝ) (h : Space → ℂ) (x : M) : V := field P a h (t,x)

end Field

/-- The assertions at one point. The frequency integral and the angular integral converge absolutely
and agree, and they depend only on the class of the datum. -/
structure Converges {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : Sphere → ℝ)
    (a : Sphere → V) (h : Space → ℂ) : Prop where
  frequency : Integrable (integrand φ a h) volume
  angular : Integrable (fun θ => F h (φ θ) θ • a θ) σ
  equal : synthesis φ a h = ∫ θ, F h (φ θ) θ • a θ ∂σ
  frequency_congr : ∀ g, h =ᵐ[volume] g → synthesis φ a h = synthesis φ a g
  angular_congr : ∀ g Q, Support Q → Datum Q g → h =ᵐ[volume] g →
    ∫ θ, F h (φ θ) θ • a θ ∂σ = ∫ θ, F g (φ θ) θ • a θ ∂σ

theorem Datum.converges {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {Q : Set Space} {h : Space → ℂ} (d : Datum Q h) (hQ : Support Q) {φ : Sphere → ℝ}
    (hφ : Measurable φ) {a : Sphere → V} (ha : StronglyMeasurable a) {C : ℝ}
    (hC : ∀ θ, ‖a θ‖ ≤ C) : Converges φ a h where
  frequency := d.integrand_integrable hQ hφ ha hC
  angular := d.angular_integrable hQ hφ ha hC
  equal := d.synthesis_angular hQ hφ ha hC
  frequency_congr _ he := synthesis_congr φ a he
  angular_congr _ _ _ d' he := integral_congr_ae
    ((Spectral.angular_congr d hQ d' he).mono fun _ hθ => hθ φ a)

/-! ### Inclusions of slices and charts -/

section Inclusion

variable [MeasurableSpace M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] in
theorem slice_point {t : ℝ} (ht : t ∈ J.carrier) :
    Measurable fun x : M => (⟨(t,x),ht,mem_univ x⟩ : ↥(space J M)) :=
  (measurable_const.prodMk measurable_id).subtype_mk

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [InnerProductSpace ℝ E]
  [ChartedSpace E M] in
theorem chart_point (χ : OpenPartialHomeomorph M E) :
    Measurable fun p : ↥(J.carrier ×ˢ χ.source) => (⟨p.val,p.2.1,mem_univ _⟩ : ↥(space J M)) :=
  measurable_subtype_coe.subtype_mk

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [InnerProductSpace ℝ E]
  [ChartedSpace E M] in
theorem chart_slice (χ : OpenPartialHomeomorph M E) {t : ℝ} (ht : t ∈ J.carrier) :
    Measurable fun x : χ.source => (⟨(t,x.val),ht,x.2⟩ : ↥(J.carrier ×ˢ χ.source)) :=
  (measurable_const.prodMk measurable_subtype_coe).subtype_mk

end Inclusion

/-! ### Amplitudes in a fixed fibre -/

section Fixed

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace M]

variable (J) in
/-- An amplitude with values in a fixed fibre, for instance a scalar or the components of a tensor
in a frame. It is Borel in the point of the slab and the angle and bounded on `K × 𝕊²` for every
compact subset `K` of the slab. -/
structure Amplitude [MeasurableSpace V] (a : ℝ × M → Sphere → V) : Prop where
  borel : Measurable fun z : ↥(space J M) × Sphere => a z.1 z.2
  bounded : ∀ K ⊆ space J M, IsCompact K → ∃ C, ∀ p ∈ K, ∀ θ, ‖a p θ‖ ≤ C

variable [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology M] [BorelSpace M]
    (P : PositivePhase D ChartPlane (univ : Set Sphere)) {a : ℝ × M → Sphere → V} {Q : Set Space}
    {h : Space → ℂ}

/-- Definition `st:gp1-s136:spectral` for amplitudes in a fixed fibre, including the scalars. -/
theorem field_spec (ha : Amplitude J a) (d : Datum Q h) (hQ : Support Q) :
    (∀ p ∈ space J M, Converges (fun θ => P.u (p.1,p.2,θ)) (a p) h) ∧
    (Measurable fun p : ↥(space J M) => field P a h p) ∧
    ∀ t ∈ J.carrier, Measurable (sliceField P a t h) := by
  letI := FiniteDimensional.proper ℂ V
  letI := FiniteDimensional.complete ℂ V
  have hφ := phase_borel P
  have h1 : Measurable fun p : ↥(space J M) => field P a h p :=
    (synthesis_borel (Y := ↥(space J M)) (a := fun p => a p) hφ ha.borel.stronglyMeasurable
      d.borel).measurable
  refine ⟨fun p hp => ?_,h1,fun t ht => ?_⟩
  · obtain ⟨C,hC⟩ := ha.bounded {p} (singleton_subset_iff.mpr hp) isCompact_singleton
    have h2 : Measurable (a p) :=
      ha.borel.comp (measurable_prodMk_left (x := (⟨p,hp⟩ : ↥(space J M))))
    exact d.converges hQ (hφ.of_uncurry_left (x := (⟨p,hp⟩ : ↥(space J M))))
      h2.stronglyMeasurable (hC p (mem_singleton p))
  · have h3 : sliceField P a t h = (fun p : ↥(space J M) => field P a h p) ∘
        fun x : M => (⟨(t,x),ht,mem_univ x⟩ : ↥(space J M)) := rfl
    rw [h3]
    exact h1.comp (slice_point ht)

end Fixed

/-! ### Covariant spacetime tensors -/

section Tensors

variable [MeasurableSpace M]

variable (J) in
/-- A complex tensor field over the slab and a parameter is jointly Borel if its components in every
product chart are Borel. -/
def BorelTensors {Y : Type*} [MeasurableSpace Y] (a : ℝ × M → Y → (ℝ × E) [×r]→L[ℝ] ℂ) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ v : Fin r → ℝ × E,
    Measurable fun z : ↥(J.carrier ×ˢ χ.source) × Y =>
      a z.1 z.2 fun i => (frame χ z.1).inverse (v i)

variable (J) in
/-- A Borel tensor field on the slab. -/
def BorelTensor (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℂ) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ v : Fin r → ℝ × E,
    Measurable fun p : ↥(J.carrier ×ˢ χ.source) => T p fun i => (frame χ p).inverse (v i)

/-- A Borel field of spacetime tensors along the slice at the time `t`. -/
def BorelSlice (t : ℝ) (T : M → (ℝ × E) [×r]→L[ℝ] ℂ) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ v : Fin r → ℝ × E,
    Measurable fun x : χ.source => T x fun i => (frame χ (t,x.val)).inverse (v i)

variable (D) in
/-- A jointly Borel section of the bundle of complex covariant spacetime tensors of rank `r` over
the slab and the angles, with observer length bounded on `K × 𝕊²` for every compact `K`. -/
structure TensorAmplitude (a : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℂ) : Prop where
  borel : BorelTensors J a
  bounded : ∀ K ⊆ space J M, IsCompact K → ∃ C, ∀ p ∈ K, ∀ θ, size D p (a p θ) ≤ C

variable {a : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℂ} {Q : Set Space} {h : Space → ℂ}

theorem BorelTensors.fibre {Y : Type*} [MeasurableSpace Y] {a : ℝ × M → Y → (ℝ × E) [×r]→L[ℝ] ℂ}
    (ha : BorelTensors J a) {p : ℝ × M} (hp : p.1 ∈ J.carrier) : StronglyMeasurable (a p) := by
  refine tensor_measurable fun v => ?_
  have h1 := ha _ (preferred_atlas p) v
  have h2 := h1.comp (measurable_prodMk_left
    (x := (⟨p,hp,preferred_source p⟩ : ↥(J.carrier ×ˢ (preferred p).source))))
  have h3 : frame (preferred p) p = ContinuousLinearMap.id ℝ (ℝ × E) :=
    ContinuousLinearMap.ext (frame_preferred p)
  have h4 : (fun θ => a p θ fun i => (frame (preferred p) p).inverse (v i)) = fun θ => a p θ v := by
    rw [h3,ContinuousLinearMap.inverse_id]
    rfl
  exact h4 ▸ h2

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem TensorAmplitude.norm_bound (ha : TensorAmplitude D a) {p : ℝ × M} (hp : p.1 ∈ J.carrier) :
    ∃ C, ∀ θ, ‖a p θ‖ ≤ C := by
  obtain ⟨C,hC⟩ := ha.bounded {p} (singleton_subset_iff.mpr ⟨hp,mem_univ _⟩) isCompact_singleton
  obtain ⟨c,hc,h1⟩ := norm_le_size (D := D) (r := r) p
  refine ⟨c * C,fun θ => (h1 _).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  rw [observerMap_norm hp]
  exact hC p (mem_singleton p) θ

variable [SecondCountableTopology M] [BorelSpace M]
    (P : PositivePhase D ChartPlane (univ : Set Sphere))

theorem chart_phase (χ : OpenPartialHomeomorph M E) :
    Measurable (Function.uncurry fun (p : ↥(J.carrier ×ˢ χ.source)) (θ : Sphere) =>
      P.u (p.1.1,p.1.2,θ)) := by
  have h1 : (Function.uncurry fun (p : ↥(J.carrier ×ˢ χ.source)) (θ : Sphere) =>
      P.u (p.1.1,p.1.2,θ)) = (Function.uncurry fun (p : ↥(space J M)) (θ : Sphere) =>
        P.u (p.1.1,p.1.2,θ)) ∘ fun z : ↥(J.carrier ×ˢ χ.source) × Sphere =>
          ((⟨z.1.val,z.1.2.1,mem_univ _⟩ : ↥(space J M)),z.2) := rfl
  rw [h1]
  exact (phase_borel P).comp (((chart_point χ).comp measurable_fst).prodMk measurable_snd)

variable {P}

/-- Both integrals converge absolutely at every point of the slab, agree and depend only on the
class of the datum. -/
theorem TensorAmplitude.converges (ha : TensorAmplitude D a) (d : Datum Q h) (hQ : Support Q)
    {p : ℝ × M} (hp : p.1 ∈ J.carrier) : Converges (fun θ => P.u (p.1,p.2,θ)) (a p) h := by
  obtain ⟨C,hC⟩ := ha.norm_bound hp
  have h1 : Measurable fun θ : Sphere => P.u (p.1,p.2,θ) :=
    (phase_borel P).of_uncurry_left (x := (⟨p,hp,mem_univ _⟩ : ↥(space J M)))
  exact d.converges hQ h1 (ha.borel.fibre hp) hC

/-- The components of the synthesis in a chart are the syntheses of the components. -/
theorem TensorAmplitude.component (ha : TensorAmplitude D a) (d : Datum Q h) (hQ : Support Q)
    {p : ℝ × M} (hp : p.1 ∈ J.carrier) (v : Fin r → ℝ × E) :
    field P a h p v = synthesis (fun θ => P.u (p.1,p.2,θ)) (fun θ => a p θ v) h :=
  synthesis_map (value v) (ha.converges d hQ hp).frequency

/-- The synthesis is a Borel section over the slab. -/
theorem TensorAmplitude.field_borel (ha : TensorAmplitude D a) (d : Datum Q h) (hQ : Support Q) :
    BorelTensor J (field P a h) := fun χ hχ v => by
  have h2 : Measurable fun p : ↥(J.carrier ×ˢ χ.source) =>
      synthesis (fun θ => P.u (p.1.1,p.1.2,θ))
        (fun θ => a p θ fun i => (frame χ p.val).inverse (v i)) h :=
    (synthesis_borel (chart_phase P χ)
      (a := fun (p : ↥(J.carrier ×ˢ χ.source)) θ => a p θ fun i => (frame χ p.val).inverse (v i))
      (ha.borel χ hχ v).stronglyMeasurable d.borel).measurable
  have h3 : (fun p : ↥(J.carrier ×ˢ χ.source) =>
      field P a h p fun i => (frame χ p.val).inverse (v i)) = fun p : ↥(J.carrier ×ˢ χ.source) =>
        synthesis (fun θ => P.u (p.1.1,p.1.2,θ))
          (fun θ => a p θ fun i => (frame χ p.val).inverse (v i)) h :=
    funext fun p => ha.component d hQ p.2.1 _
  rw [h3]
  exact h2

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [SecondCountableTopology M]
  [BorelSpace M] in
/-- The restriction of a Borel field to a slice is Borel. -/
theorem BorelTensor.slice {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℂ} (hT : BorelTensor J T) {t : ℝ}
    (ht : t ∈ J.carrier) : BorelSlice t fun x => T (t,x) := fun χ hχ v => by
  have h1 : (fun x : χ.source => T (t,x.val) fun i => (frame χ (t,x.val)).inverse (v i)) =
      (fun p : ↥(J.carrier ×ˢ χ.source) => T p fun i => (frame χ p.val).inverse (v i)) ∘
        fun x : χ.source => (⟨(t,x.val),ht,x.2⟩ : ↥(J.carrier ×ˢ χ.source)) := rfl
  rw [h1]
  exact (hT χ hχ v).comp (chart_slice χ ht)

variable (P) in
/-- Definition `st:gp1-s136:spectral` for covariant tensors. Both integrals converge absolutely at
every point of the slab, agree and depend only on the class of the datum. The synthesis is a Borel
section over the slab and over every slice. -/
theorem tensor_spec (ha : TensorAmplitude D a) (d : Datum Q h) (hQ : Support Q) :
    (∀ p ∈ space J M, Converges (fun θ => P.u (p.1,p.2,θ)) (a p) h) ∧
    BorelTensor J (field P a h) ∧ ∀ t ∈ J.carrier, BorelSlice t (sliceField P a t h) :=
  ⟨fun _ hp => ha.converges d hQ hp.1,ha.field_borel d hQ,
    fun _ ht => (ha.field_borel d hQ).slice ht⟩

variable (P) in
/-- The observer length of the synthesis is at most the supremum of the length of the amplitude
over the angles, times the mean of the datum. -/
theorem field_size (ha : TensorAmplitude D a) (d : Datum Q h) (hQ : Support Q) {p : ℝ × M}
    (hp : p.1 ∈ J.carrier) {C : ℝ} (hC : ∀ θ, size D p (a p θ) ≤ C) :
    ENNReal.ofReal (size D p (field P a h p)) ≤
      ENNReal.ofReal C * (volume Q ^ (1/2 : ℝ) * eLpNorm h 2 volume) := by
  have h1 := (ha.converges (P := P) d hQ hp).frequency
  have h2 := Datum.synthesis_norm (a := fun θ => observerMap D p (a p θ)) (C := C)
    (fun θ => (observerMap_norm hp _).trans_le (hC θ)) d fun θ => P.u (p.1,p.2,θ)
  rw [← synthesis_map (observerMap D p) h1,← ofReal_norm,observerMap_norm hp] at h2
  exact h2

end Tensors

end Curvature.Aggregation.Spectral
