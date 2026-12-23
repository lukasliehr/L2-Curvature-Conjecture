import Curvature.Measure.Coarea.SlabDivergence.Maps
import Curvature.Measure.Coarea.Integrals

/-!
# Integration by parts for a field on a slab with caps

The first and the second formula of `st:coarea:slab-divergence` applied to
`fhX`, for a C¹ field `X` and complex functions `f, h` of class C¹ whose
supports have a compact intersection with the slab. The field `X` may be
transversal to the caps, and the cap terms carry `nX(t)` and `X(t)`. Both
`sc:coarea:adjoints` and `sc:coarea:ambient-null-adjoint` are special cases.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Coarea

open Harmonic (X)

theorem complexPart_mul (z : ℂ) (r : ℝ) : complexPart (z.re * r) (z.im * r) = z * r := by
  unfold complexPart
  push_cast
  linear_combination (r : ℂ) * Complex.re_add_im z

theorem complexPart_self (z : ℂ) : complexPart z.re z.im = z := Complex.re_add_im z

theorem complexPart_add (x y z w : ℝ) :
    complexPart (x + z) (y + w) = complexPart x y + complexPart z w := by
  unfold complexPart
  push_cast
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

section Support

variable {f w : M → ℂ} {Y : ∀ p : M, TangentSpace I p} {K : Set M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem along_zero {p : M} (hp : p ∉ tsupport f) (v : TangentSpace I p) :
    mvfderiv I f p v = 0 := by
  have he : f =ᶠ[𝓝 p] fun _ => (0:ℂ) := notMem_tsupport_iff_eventuallyEq.mp hp
  exact (DFunLike.congr_fun (he.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℂ))) v).trans
    (DFunLike.congr_fun (mfderiv_const (I := I) (I' := 𝓘(ℝ,ℂ))) v)

end Support

namespace TemporalSlab

local notation "S" => 𝓘(ℝ,X)

variable {J : Time.Domain} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace X (P r)] {j : ∀ r, P r → M} (h : TemporalSlab (V := X) I g J t P j)
    [∀ r, IsManifold S ∞ (P r)] (hatlas : HasChartExtensions I I (id : M → M)) {t₁ t₂ : J}
    (hs : t₁.val < t₂.val) [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [∀ r, MeasurableSpace (P r)]
    [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)] {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (a : OrthonormalBasis ι ℝ E)
    (b : OrthonormalBasis κ ℝ X) {Y : ∀ p : M, TangentSpace I p} {f w : M → ℂ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [∀ r, IsManifold S ∞ (P r)]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- The compact set carrying all the integrands. -/
theorem integrable_support [T2Space M] [MeasurableSpace M] [BorelSpace M] {ν : Measure M}
    (hν : ∀ K, IsCompact K → ν K < ⊤) {A : Set M} (hA : MeasurableSet A)
    (hK : IsCompact (tsupport f ∩ tsupport w ∩ A)) {F : M → ℂ} (hF : Continuous F)
    (h₀ : ∀ p, p ∉ tsupport f ∩ tsupport w → F p = 0) : IntegrableOn F A ν := by
  haveI : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => hν K hK⟩
  refine IntegrableOn.of_forall_sdiff_eq_zero (hF.continuousOn.integrableOn_compact hK) hA ?_
  exact fun p hp => h₀ p fun hq => hp.2 ⟨hq,hp.1⟩

section

variable (hY : IsC1Field I Y) (hf : IsC1Map I f) (hw : IsC1Map I w)
include h hatlas hs hY hf hw

/-- Integration by parts for `dV`. -/
theorem volume_parts (hK : IsCompact (tsupport f ∩ tsupport w ∩ t ⁻¹' Icc t₁.val t₂.val)) :
    IntegrableOn (fun p => f p * mvfderiv I w p (Y p)) (t ⁻¹' Icc t₁.val t₂.val) (h.dV a) ∧
    IntegrableOn (fun p => w p * (mvfderiv I f p (Y p) +
      (divergence h.metric.toSmoothMetric Y p : ℂ) * f p)) (t ⁻¹' Icc t₁.val t₂.val) (h.dV a) ∧
    (∀ r : J, r.val ∈ Icc t₁.val t₂.val → Integrable (fun q => f (j r q) * w (j r q) *
      ((lapse I g t (j r q) * mvfderiv I t (j r q) (Y (j r q)) : ℝ) : ℂ)) (h.sliceVolume b r)) ∧
    ∫ p in t ⁻¹' Icc t₁.val t₂.val, f p * mvfderiv I w p (Y p) ∂h.dV a =
      -(∫ p in t ⁻¹' Icc t₁.val t₂.val, w p * (mvfderiv I f p (Y p) +
          (divergence h.metric.toSmoothMetric Y p : ℂ) * f p) ∂h.dV a) +
      ((∫ q, f (j t₂ q) * w (j t₂ q) * ((lapse I g t (j t₂ q) *
          mvfderiv I t (j t₂ q) (Y (j t₂ q)) : ℝ) : ℂ) ∂h.sliceVolume b t₂) -
        ∫ q, f (j t₁ q) * w (j t₁ q) * ((lapse I g t (j t₁ q) *
          mvfderiv I t (j t₁ q) (Y (j t₁ q)) : ℝ) : ℂ) ∂h.sliceVolume b t₁) := by
  let A := t ⁻¹' Icc t₁.val t₂.val
  let hg := h.metric.toSmoothMetric
  let φ := fun p => f p * w p
  have hφ : IsC1Map I φ := hf.mul hw
  have hre : IsC1Map I fun p => (φ p).re := hφ.linear Complex.reCLM
  have him : IsC1Map I fun p => (φ p).im := hφ.linear Complex.imCLM
  have hV := hY.smul hre
  have hW := hY.smul him
  have hA : MeasurableSet A := (isClosed_Icc.preimage h.clock.continuous).measurableSet
  have h₀ : ∀ p ∈ A, p ∉ tsupport f ∩ tsupport w ∩ A →
      (φ p).re • Y p = 0 ∧ (φ p).im • Y p = 0 := by
    intro p hp hq
    have hz : φ p = 0 := by
      by_contra hne
      exact hq ⟨⟨subset_tsupport f (left_ne_zero_of_mul hne),
        subset_tsupport w (right_ne_zero_of_mul hne)⟩,hp⟩
    rw [hz]
    exact ⟨zero_smul _ _,zero_smul _ _⟩
  obtain ⟨C,-⟩ := h.slab_manifold hatlas hs
  obtain ⟨c₁,c₂,c₃⟩ := h.slab_divergence_complex hatlas hs a b hK (hV.on A) (hW.on A) h₀
  have hdiv : EqOn (fun p => complexPart (divergenceOn I g A (fun q => (φ q).re • Y q) p)
      (divergenceOn I g A (fun q => (φ q).im • Y q) p))
      (fun p => f p * mvfderiv I w p (Y p) + w p * (mvfderiv I f p (Y p) +
        (divergence hg Y p : ℂ) * f p)) A := by
    intro p hp
    have e₁ := C.divergenceOn_field h.metric hatlas hV ⟨p,hp⟩
    have e₂ := C.divergenceOn_field h.metric hatlas hW ⟨p,hp⟩
    have d₁ := hφ.linear_deriv Complex.reCLM p (Y p)
    have d₂ := hφ.linear_deriv Complex.imCLM p (Y p)
    change mvfderiv I (fun q => (φ q).re) p (Y p) = (mvfderiv I φ p (Y p)).re at d₁
    change mvfderiv I (fun q => (φ q).im) p (Y p) = (mvfderiv I φ p (Y p)).im at d₂
    refine (congrArg₂ complexPart e₁ e₂).trans ?_
    rw [divergence_smul _ hY hre,divergence_smul _ hY him,d₁,d₂,complexPart_add,complexPart_self,
      complexPart_mul]
    refine (congrArg (· + φ p * (divergence hg Y p : ℂ)) (hf.mul_deriv hw p (Y p))).trans ?_
    ring
  have hflux (r : J) : (fun q => (lapse I g t (j r q) : ℂ) * complexPart
      (mvfderiv I t (j r q) ((φ (j r q)).re • Y (j r q)))
      (mvfderiv I t (j r q) ((φ (j r q)).im • Y (j r q)))) =
      fun q => f (j r q) * w (j r q) *
        ((lapse I g t (j r q) * mvfderiv I t (j r q) (Y (j r q)) : ℝ) : ℂ) := by
    funext q
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,complexPart_mul]
    push_cast
    ring
  have i₁ : IntegrableOn (fun p => f p * mvfderiv I w p (Y p)) A (h.dV a) :=
    integrable_support (h.dV_properties a).2.1 hA hK
      (hf.continuous.mul (hw.continuous_along hY)) fun p hp => by
        by_cases hq : p ∈ tsupport f
        · rw [along_zero (fun hw' => hp ⟨hq,hw'⟩),mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hq,zero_mul]
  have i₂ : IntegrableOn (fun p => w p * (mvfderiv I f p (Y p) +
      (divergence hg Y p : ℂ) * f p)) A (h.dV a) :=
    integrable_support (h.dV_properties a).2.1 hA hK
      (hw.continuous.mul ((hf.continuous_along hY).add ((Complex.continuous_ofReal.comp
        (continuous_divergence hg hatlas hY)).mul hf.continuous))) fun p hp => by
        by_cases hq : p ∈ tsupport f
        · rw [image_eq_zero_of_notMem_tsupport (fun hw' => hp ⟨hq,hw'⟩),zero_mul]
        · rw [along_zero hq,image_eq_zero_of_notMem_tsupport hq,mul_zero,add_zero,mul_zero]
  refine ⟨i₁,i₂,fun r hr => (hflux r) ▸ c₂ r hr,?_⟩
  rw [setIntegral_congr_fun hA hdiv,integral_add i₁ i₂,hflux,hflux] at c₃
  exact eq_neg_add_of_add_eq ((add_comm _ _).trans c₃)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Integration by parts for `dt dμ`. -/
theorem joint_parts (hn : IsC1Map I (lapse I g t))
    (hK : IsCompact (tsupport f ∩ tsupport w ∩ t ⁻¹' Icc t₁.val t₂.val)) :
    IntegrableOn (fun p => f p * mvfderiv I w p (Y p)) (t ⁻¹' Icc t₁.val t₂.val) (h.joint b) ∧
    IntegrableOn (fun p => w p * (mvfderiv I f p (Y p) + ((divergence h.metric.toSmoothMetric Y p -
      mvfderiv I (fun q => Real.log (lapse I g t q)) p (Y p) : ℝ) : ℂ) * f p))
        (t ⁻¹' Icc t₁.val t₂.val) (h.joint b) ∧
    (∀ r : J, r.val ∈ Icc t₁.val t₂.val → Integrable (fun q => f (j r q) * w (j r q) *
      ((mvfderiv I t (j r q) (Y (j r q)) : ℝ) : ℂ)) (h.sliceVolume b r)) ∧
    ∫ p in t ⁻¹' Icc t₁.val t₂.val, f p * mvfderiv I w p (Y p) ∂h.joint b =
      -(∫ p in t ⁻¹' Icc t₁.val t₂.val, w p * (mvfderiv I f p (Y p) +
          ((divergence h.metric.toSmoothMetric Y p -
            mvfderiv I (fun q => Real.log (lapse I g t q)) p (Y p) : ℝ) : ℂ) * f p) ∂h.joint b) +
      ((∫ q, f (j t₂ q) * w (j t₂ q) *
          ((mvfderiv I t (j t₂ q) (Y (j t₂ q)) : ℝ) : ℂ) ∂h.sliceVolume b t₂) -
        ∫ q, f (j t₁ q) * w (j t₁ q) *
          ((mvfderiv I t (j t₁ q) (Y (j t₁ q)) : ℝ) : ℂ) ∂h.sliceVolume b t₁) := by
  let A := t ⁻¹' Icc t₁.val t₂.val
  let hg := h.metric.toSmoothMetric
  let φ := fun p => f p * w p
  let l := fun p => Real.log (lapse I g t p)
  have hl : IsC1Map I l := hn.log fun p => (h.lapse_pos p).ne'
  have hφ : IsC1Map I φ := hf.mul hw
  have hre : IsC1Map I fun p => (φ p).re := hφ.linear Complex.reCLM
  have him : IsC1Map I fun p => (φ p).im := hφ.linear Complex.imCLM
  have hV := hY.smul hre
  have hW := hY.smul him
  have hA : MeasurableSet A := (isClosed_Icc.preimage h.clock.continuous).measurableSet
  have h₀ : ∀ p ∈ A, p ∉ tsupport f ∩ tsupport w ∩ A →
      (φ p).re • Y p = 0 ∧ (φ p).im • Y p = 0 := by
    intro p hp hq
    have hz : φ p = 0 := by
      by_contra hne
      exact hq ⟨⟨subset_tsupport f (left_ne_zero_of_mul hne),
        subset_tsupport w (right_ne_zero_of_mul hne)⟩,hp⟩
    rw [hz]
    exact ⟨zero_smul _ _,zero_smul _ _⟩
  obtain ⟨C,-⟩ := h.slab_manifold hatlas hs
  obtain ⟨c₁,c₂,c₃⟩ := h.slab_divergence_joint_complex hatlas hs b hK (hV.on A) (hW.on A)
    (hn.on A) h₀
  have hlog (V : ∀ p : M, TangentSpace I p) {p : M} (hp : p ∈ A) :
      derivativeOn I A l V p = mvfderiv I l p (V p) := by
    have ha := mem_extChartAt_source (I := I) p
    obtain ⟨F,U,D⟩ := hl p p ha
    have e := C.derivativeOn_eq (V := V) (hl.on A) (p := ⟨p,hp⟩) (a := p) ha
      ⟨D.isOpen,D.mem,D.regular,fun z _ hz hu => D.agrees z hz hu⟩
    exact e.trans (DFunLike.congr_fun (D.deriv ha).mfderiv (V p)).symm
  have hdiv : EqOn (fun p => complexPart (slabTerm I g t A (fun q => (φ q).re • Y q) p)
      (slabTerm I g t A (fun q => (φ q).im • Y q) p))
      (fun p => f p * mvfderiv I w p (Y p) + w p * (mvfderiv I f p (Y p) +
        ((divergence hg Y p - mvfderiv I l p (Y p) : ℝ) : ℂ) * f p)) A := by
    intro p hp
    have e₁ := C.divergenceOn_field h.metric hatlas hV ⟨p,hp⟩
    have e₂ := C.divergenceOn_field h.metric hatlas hW ⟨p,hp⟩
    have d₁ := hφ.linear_deriv Complex.reCLM p (Y p)
    have d₂ := hφ.linear_deriv Complex.imCLM p (Y p)
    change mvfderiv I (fun q => (φ q).re) p (Y p) = (mvfderiv I φ p (Y p)).re at d₁
    change mvfderiv I (fun q => (φ q).im) p (Y p) = (mvfderiv I φ p (Y p)).im at d₂
    have s₁ : slabTerm I g t A (fun q => (φ q).re • Y q) p = (mvfderiv I φ p (Y p)).re +
        (φ p).re * (divergence hg Y p - mvfderiv I l p (Y p)) := by
      refine (congrArg₂ (· - ·) e₁ (hlog _ hp)).trans ?_
      rw [divergence_smul _ hY hre,d₁,map_smul,smul_eq_mul]
      ring
    have s₂ : slabTerm I g t A (fun q => (φ q).im • Y q) p = (mvfderiv I φ p (Y p)).im +
        (φ p).im * (divergence hg Y p - mvfderiv I l p (Y p)) := by
      refine (congrArg₂ (· - ·) e₂ (hlog _ hp)).trans ?_
      rw [divergence_smul _ hY him,d₂,map_smul,smul_eq_mul]
      ring
    refine (congrArg₂ complexPart s₁ s₂).trans ?_
    rw [complexPart_add,complexPart_self,complexPart_mul]
    refine (congrArg (· + φ p * ((divergence hg Y p - mvfderiv I l p (Y p) : ℝ) : ℂ))
      (hf.mul_deriv hw p (Y p))).trans ?_
    ring
  have hflux (r : J) : (fun q => complexPart
      (mvfderiv I t (j r q) ((φ (j r q)).re • Y (j r q)))
      (mvfderiv I t (j r q) ((φ (j r q)).im • Y (j r q)))) =
      fun q => f (j r q) * w (j r q) * ((mvfderiv I t (j r q) (Y (j r q)) : ℝ) : ℂ) := by
    funext q
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,complexPart_mul]
  have i₁ : IntegrableOn (fun p => f p * mvfderiv I w p (Y p)) A (h.joint b) :=
    integrable_support (h.joint_properties b).2.1 hA hK
      (hf.continuous.mul (hw.continuous_along hY)) fun p hp => by
        by_cases hq : p ∈ tsupport f
        · rw [along_zero (fun hw' => hp ⟨hq,hw'⟩),mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hq,zero_mul]
  have i₂ : IntegrableOn (fun p => w p * (mvfderiv I f p (Y p) +
      ((divergence hg Y p - mvfderiv I l p (Y p) : ℝ) : ℂ) * f p)) A (h.joint b) :=
    integrable_support (h.joint_properties b).2.1 hA hK
      (hw.continuous.mul ((hf.continuous_along hY).add ((Complex.continuous_ofReal.comp
        ((continuous_divergence hg hatlas hY).sub (hl.continuous_along hY))).mul
          hf.continuous))) fun p hp => by
        by_cases hq : p ∈ tsupport f
        · rw [image_eq_zero_of_notMem_tsupport (fun hw' => hp ⟨hq,hw'⟩),zero_mul]
        · rw [along_zero hq,image_eq_zero_of_notMem_tsupport hq,mul_zero,add_zero,mul_zero]
  refine ⟨i₁,i₂,fun r hr => (hflux r) ▸ c₂ r hr,?_⟩
  rw [setIntegral_congr_fun hA hdiv,integral_add i₁ i₂,hflux,hflux] at c₃
  exact eq_neg_add_of_add_eq ((add_comm _ _).trans c₃)

end

end TemporalSlab

section Formal

/-- Item C4 of `st:coarea:conventions` for complex test functions: `Y^*_ν = -Y - δ` on the
given class of pairs, with both integrands integrable. -/
def HasComplexAdjoint [MeasurableSpace M] (I : ModelWithCorners ℝ E H) (ν : Measure M)
    (Y : ∀ p : M, TangentSpace I p) (δ : M → ℝ) (tests : Set ((M → ℂ) × (M → ℂ))) : Prop :=
  IsC1Field I Y ∧ Measurable δ ∧ ∀ f w, (f,w) ∈ tests →
    Integrable (fun p => f p * mvfderiv I w p (Y p)) ν ∧
    Integrable (fun p => w p * (mvfderiv I f p (Y p) + (δ p : ℂ) * f p)) ν ∧
    ∫ p, f p * mvfderiv I w p (Y p) ∂ν =
      -∫ p, w p * (mvfderiv I f p (Y p) + (δ p : ℂ) * f p) ∂ν

omit [FiniteDimensional ℝ E] in
/-- The complex adjoint formula contains the real one. -/
theorem HasComplexAdjoint.real [IsManifold I 1 M] [MeasurableSpace M] {ν : Measure M}
    {Y : ∀ p : M, TangentSpace I p} {δ : M → ℝ} {tests : Set ((M → ℂ) × (M → ℂ))}
    (h : HasComplexAdjoint I ν Y δ tests) :
    HasFormalAdjoint I ν Y δ {q | IsC1Map I q.1 ∧ IsC1Map I q.2 ∧
      ((fun p => (q.1 p : ℂ),fun p => (q.2 p : ℂ)) : (M → ℂ) × (M → ℂ)) ∈ tests} := by
  refine ⟨h.1.contMDiff,h.2.1,fun f w ⟨hf,hw,ht⟩ => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h.2.2 _ _ ht
  have d (k : M → ℝ) (hk : IsC1Map I k) (p : M) (v : TangentSpace I p) :
      mvfderiv I (fun q => (k q : ℂ)) p v = ((mvfderiv I k p v : ℝ) : ℂ) :=
    hk.linear_deriv Complex.ofRealCLM p v
  have e₁ : (fun p => (f p : ℂ) * mvfderiv I (fun q => (w q : ℂ)) p (Y p)) =
      fun p => ((f p * mvfderiv I w p (Y p) : ℝ) : ℂ) := by
    funext p
    rw [d w hw]
    push_cast
    rfl
  have e₂ : (fun p => (w p : ℂ) * (mvfderiv I (fun q => (f q : ℂ)) p (Y p) + (δ p : ℂ) * f p)) =
      fun p => ((w p * (mvfderiv I f p (Y p) + δ p * f p) : ℝ) : ℂ) := by
    funext p
    rw [d f hf]
    push_cast
    rfl
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [e₁,e₂,integral_complex_ofReal,integral_complex_ofReal] at h₃
  exact ⟨by simpa using h₁.re,by simpa using h₂.re,by exact_mod_cast h₃⟩

end Formal

end Curvature.Coarea
