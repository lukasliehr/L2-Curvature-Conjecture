import Curvature.ProductSlab.Atoms.Budget
import Curvature.ProductSlab.Atoms.NullForm
import Curvature.ProductSlab.Impulse.CutIntegral

/-!
# Birth representations with local derivatives

Definition `st:fm163-1:birth-data`. The births are one initial point of mass one and the interval
`[0,S]` with Lebesgue measure. The local maps `h ↦ D'Ph` are bounded into `L²(C,dℳ)` for compact C,
the time levels are null sets, and the cuts are contractive. Hence the cut family is Bochner
integrable. Its integrals on the cylinders are compatible with restriction, so they are the classes
of one field on the closed slab, which represents the weak derivative of B.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Impulse (along mask masked masked_ae masked_le cut_integral)
open Restart.Completed (ofFunction ofFunction_apply)
open Wave (Point)
open Wave.Normal

variable {S : ℝ}

/-- The births: one initial point `∗` and the interval `[0,S]`. -/
abbrev Births (S : ℝ) := Unit ⊕ Icc (0:ℝ) S

/-- Lebesgue measure on the interval of births. -/
abbrev intervalMeasure (S : ℝ) : Measure (Icc (0:ℝ) S) := (volume : Measure ℝ).comap Subtype.val

/-- The measure ν on the births, of mass one at `∗` and Lebesgue measure on `[0,S]`. -/
def birthMeasure (S : ℝ) : Measure (Births S) :=
  (Measure.dirac ()).map Sum.inl + (intervalMeasure S).map Sum.inr

/-- The birth times `s_∗ = 0` and `s_γ = γ`. -/
def birthTime : Births S → ℝ := Sum.elim (fun _ => 0) Subtype.val

section Measure

theorem birthTime_measurable : Measurable (birthTime (S := S)) :=
  measurable_const.sumElim measurable_subtype_coe

theorem birthTime_mem (h₀ : 0 ≤ S) (γ : Births S) : birthTime γ ∈ Icc 0 S := by
  rcases γ with u | s
  · exact ⟨le_rfl,h₀⟩
  · exact s.property

theorem embedding_point : MeasurableEmbedding (Sum.inl : Unit → Births S) :=
  ⟨Sum.inl_injective,measurable_inl,fun _ hs => measurableSet_inl_image.mpr hs⟩

theorem embedding_interval : MeasurableEmbedding (Sum.inr : Icc (0:ℝ) S → Births S) :=
  ⟨Sum.inr_injective,measurable_inr,fun _ hs => measurableSet_inr_image.mpr hs⟩

theorem lintegral_births (f : Births S → ℝ≥0∞) :
    ∫⁻ γ, f γ ∂birthMeasure S = f (.inl ()) + ∫⁻ s, f (.inr s) ∂intervalMeasure S := by
  rw [birthMeasure,lintegral_add_measure,embedding_point.lintegral_map,
    embedding_interval.lintegral_map,lintegral_dirac]

theorem intervalMeasure_univ (S : ℝ) : intervalMeasure S univ = ENNReal.ofReal S := by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,image_univ,
    Subtype.range_coe,Real.volume_Icc,sub_zero]

/-- The total mass is `1 + S`. -/
theorem birthMeasure_univ (h₀ : 0 ≤ S) : birthMeasure S univ = ENNReal.ofReal (1 + S) := by
  rw [← lintegral_one,lintegral_births,lintegral_one,ENNReal.ofReal_add zero_le_one h₀,
    ENNReal.ofReal_one,intervalMeasure_univ]

instance : IsFiniteMeasure (birthMeasure S) := ⟨by
  rw [← lintegral_one,lintegral_births,lintegral_one,intervalMeasure_univ]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.ofReal_lt_top⟩⟩

variable {X : Type*} [NormedAddCommGroup X] {h : Births S → X}

/-- Integrability is integrability on the interval. -/
theorem integrable_births :
    Integrable h (birthMeasure S) ↔ Integrable (fun s => h (.inr s)) (intervalMeasure S) := by
  rw [birthMeasure,integrable_add_measure,embedding_point.integrable_map_iff,
    embedding_interval.integrable_map_iff]
  exact ⟨fun h => h.2,fun h => ⟨integrable_dirac (by finiteness),h⟩⟩

variable [NormedSpace ℝ X]

theorem integral_births [CompleteSpace X] (hh : Integrable h (birthMeasure S)) :
    ∫ γ, h γ ∂birthMeasure S = h (.inl ()) + ∫ s, h (.inr s) ∂intervalMeasure S := by
  rw [birthMeasure] at hh ⊢
  have hi := integrable_add_measure.mp hh
  rw [integral_add_measure hi.1 hi.2,embedding_point.integral_map,
    embedding_interval.integral_map,integral_dirac]

end Measure

variable {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B B' : Set (Point 3)}

namespace Product

variable (P) in
theorem level_null (B : Set (Point 3)) (t : ℝ) : P.volumeOn B (Prod.fst ⁻¹' {t}) = 0 := by
  refine (P.volumeOn_ac B) (Measure.restrict_le_self.absolutelyContinuous ?_)
  refine measure_mono_null (fun p hp => ?_) (volume_time t univ)
  exact ⟨hp,mem_univ p.2⟩

/-- The integral `∫ 1_{t ≥ s_γ} Th_γ dν(γ)` for a bounded map T into the classes on B. -/
def births (T : X →L[ℝ] Lp ℂ 2 (P.volumeOn B)) (h : Births S → X) : Lp ℂ 2 (P.volumeOn B) :=
  ∫ γ, masked ℝ Prod.fst (birthTime γ) (T (h γ)) ∂birthMeasure S

/-- The cut family is Bochner integrable and its integral is at most `‖T‖∫‖h‖dν`. -/
theorem births_integrable (T : X →L[ℝ] Lp ℂ 2 (P.volumeOn B)) {h : Births S → X}
    (hh : Integrable h (birthMeasure S)) :
    Integrable (fun γ => masked ℝ Prod.fst (birthTime γ) (T (h γ))) (birthMeasure S) ∧
      ‖births T h‖ ≤ ‖T‖ * ∫ γ, ‖h γ‖ ∂birthMeasure S :=
  cut_integral (𝕜 := ℝ) (I := univ) measurable_fst (P.level_null B)
    (normSeminorm ℝ (Lp ℂ 2 (P.volumeOn B))) (M := 1)
    (fun y => ⟨by rw [inv_one,one_mul]; exact le_rfl,by rw [one_mul]; exact le_rfl⟩)
    (fun s _ g => masked_le measurable_fst s g) T (fun x => T.le_opNorm x) birthTime_measurable
    (.of_forall fun _ => mem_univ _) hh

theorem births_congr (T : X →L[ℝ] Lp ℂ 2 (P.volumeOn B)) {h h' : Births S → X}
    (he : h =ᵐ[birthMeasure S] h') : births T h = births T h' :=
  integral_congr_ae (he.mono fun γ hγ =>
    congrArg (fun x => masked ℝ Prod.fst (birthTime γ) (T x)) hγ)

theorem narrow_masked (hr : B ⊆ B') (s : ℝ) (F : Lp ℂ 2 (P.volumeOn B')) :
    P.narrow hr (masked ℝ Prod.fst s F) = masked ℝ Prod.fst s (P.narrow hr F) := by
  have hl := (Measure.absolutelyContinuous_of_le (P.volumeOn_mono hr)).ae_le
    (masked_ae (𝕜 := ℝ) measurable_fst s F)
  refine Lp.ext ?_
  filter_upwards [P.narrow_ae hr (masked ℝ Prod.fst s F),hl,P.narrow_ae hr F,
    masked_ae (𝕜 := ℝ) measurable_fst s (P.narrow hr F)] with p h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄,h₃]

/-- The integrals are compatible with restriction to smaller sets. -/
theorem narrow_births (hr : B ⊆ B') (T : X →L[ℝ] Lp ℂ 2 (P.volumeOn B')) {h : Births S → X}
    (hh : Integrable h (birthMeasure S)) :
    P.narrow hr (births T h) = births ((P.narrow hr).comp T) h := by
  rw [births,← (P.narrow hr).integral_comp_comm (births_integrable T hh).1]
  exact integral_congr_ae (.of_forall fun γ => narrow_masked hr _ _)

end Product

namespace AtomData

open Product

variable {K : ℝ} [CompleteSpace X] [SeparableSpace X] (D : AtomData P K X) {h h' : Births S → X}

/-- The field on the closed slab with the classes `∫ 1_{t ≥ s_γ} e_iPh_γ dν(γ)`. -/
def birthFirst (h : Births S → X) (i : Fin 3) : Point 3 → ℂ :=
  P.paste fun L => births (D.first L i) h

/-- The field on the closed slab with the classes `∫ 1_{t ≥ s_γ} e_ie_kPh_γ dν(γ)`. -/
def birthSecond (h : Births S → X) (i k : Fin 3) : Point 3 → ℂ :=
  P.paste fun L => births (D.second L i k) h

/-- On every compact set of the closed slab the fields have the classes of the Bochner integrals. -/
theorem birth_ae (hh : Integrable h (birthMeasure S)) (hB : IsCompact B) (hs : B ⊆ strip 0 S)
    (i k : Fin 3) : D.birthFirst h i =ᵐ[P.volumeOn B] births (D.firstOn hB hs i) h ∧
      D.birthSecond h i k =ᵐ[P.volumeOn B] births (D.secondOn hB hs i k) h := by
  have hm {T : ∀ L : ℝ, X →L[ℝ] Lp ℂ 2 (P.volumeOn (Impulse.cylinder S L))}
      (hT : ∀ {L L' : ℝ}, L ≤ L' → ∀ x, T L' x =ᵐ[P.volumeOn (Impulse.cylinder S L)] T L x)
      (L : ℝ) : P.paste (fun L => births (T L) h) =ᵐ[P.volumeOn (Impulse.cylinder S L)]
        births (T L) h := by
    refine P.paste_ae (T := fun L => births (T L) h) (fun {L L'} hL => ?_) L
    have he : (P.narrow (cylinder_mono hL)).comp (T L') = T L :=
      ContinuousLinearMap.ext fun x => Lp.ext
        ((P.narrow_ae (cylinder_mono hL) (T L' x)).trans (hT hL x))
    rw [← he,← narrow_births _ _ hh]
    exact (P.narrow_ae _ _).symm
  obtain ⟨L,hL⟩ := exists_cylinder hB hs
  have hn {T : X →L[ℝ] Lp ℂ 2 (P.volumeOn (Impulse.cylinder S L))}
      {T' : X →L[ℝ] Lp ℂ 2 (P.volumeOn B)} (he : (P.narrow hL).comp T = T') {f : Point 3 → ℂ}
      (hf : f =ᵐ[P.volumeOn (Impulse.cylinder S L)] births T h) :
      f =ᵐ[P.volumeOn B] births T' h := by
    rw [← he,← narrow_births _ _ hh]
    exact EventuallyEq.trans ((Measure.absolutelyContinuous_of_le (P.volumeOn_mono hL)).ae_le hf)
      (P.narrow_ae hL (births T h)).symm
  have hr := D.restrict_local hB hs (Impulse.cylinder_compact S L) (cylinder_strip L) hL i k
  rw [(D.local_cylinder L i k).1,(D.local_cylinder L i k).2] at hr
  exact ⟨hn hr.1 (hm (fun hL x => D.first_mono hL i x) L),
    hn hr.2 (hm (fun hL x => D.second_mono hL i k x) L)⟩

theorem birth_square (hh : Integrable h (birthMeasure S)) (i k : Fin 3) (L : ℝ) :
    MemLp (D.birthFirst h i) 2 (P.volumeOn (Impulse.cylinder S L)) ∧
      MemLp (D.birthSecond h i k) 2 (P.volumeOn (Impulse.cylinder S L)) := by
  have he := D.birth_ae hh (Impulse.cylinder_compact S L) (cylinder_strip L) i k
  exact ⟨(Lp.memLp _).ae_eq he.1.symm,(Lp.memLp _).ae_eq he.2.symm⟩

/-- **Definition** `st:fm163-1:birth-data`. The scalar distribution `T` on the open slab is
represented by the births h: h is strongly measurable with `∫‖h‖dν < ∞`, and the weak derivatives
`e_iT` and `e_ie_kT` are the fields with the classes `∫ 1_{t ≥ s_γ} D'Ph_γ dν(γ)` in `L²(C,dℳ)` on
the compact cylinders C of the closed slab. -/
structure BirthRepresentation (T : 𝓓'(openStrip 0 S, ℂ)) (h : Births S → X) : Prop where
  measurable : StronglyMeasurable h
  finite : ∫⁻ γ, ‖h γ‖ₑ ∂birthMeasure S < ⊤
  first : ∀ i, along (P.smooth_frame i) T = ofFunction volume (openStrip 0 S) (D.birthFirst h i)
  second : ∀ i k, along (P.smooth_frame i) (along (P.smooth_frame k) T) =
    ofFunction volume (openStrip 0 S) (D.birthSecond h i k)

variable {D} {T : 𝓓'(openStrip 0 S, ℂ)}

theorem BirthRepresentation.integrable (H : D.BirthRepresentation T h) :
    Integrable h (birthMeasure S) := ⟨H.measurable.aestronglyMeasurable,H.finite⟩

/-- Locally square integrable functions with the same distribution agree almost everywhere. -/
theorem local_unique {v w : Point 3 → ℂ}
    (hv : ∀ L, MemLp v 2 (P.volumeOn (Impulse.cylinder S L)))
    (hw : ∀ L, MemLp w 2 (P.volumeOn (Impulse.cylinder S L)))
    (he : ofFunction volume (openStrip 0 S) v = ofFunction volume (openStrip 0 S) w) :
    v =ᵐ[P.vol] w := by
  have h₁ := P.locally_integrable hv
  have h₂ := P.locally_integrable hw
  have hz : (v - w) =ᵐ[volume.restrict (openStrip 0 S)] 0 := by
    refine Sobolev.test_separation (h₁.sub h₂) fun φ => ?_
    have h := congrArg (fun T : 𝓓'(openStrip 0 S, ℂ) => T φ) he
    change ofFunction volume (openStrip 0 S) v φ = ofFunction volume (openStrip 0 S) w φ at h
    rw [ofFunction_apply h₁,ofFunction_apply h₂] at h
    rw [Sobolev.test_integral_eq]
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (Sobolev.integrable_test_smul h₁ φ) (Sobolev.integrable_test_smul h₂ φ),h,
      sub_self]
  rw [Impulse.open_strip_measure,slab_measure] at hz
  filter_upwards [(P.volumeOn_ac _).ae_le hz] with p hp
  exact sub_eq_zero.mp hp

/-- The definition in terms of the compact cylinders: the weak derivatives are locally square
integrable functions, and on every compact cylinder `C = J × Q` in the closed slab their classes are
the Bochner integrals of the cut families, which exist and have norm at most `‖L_C‖∫‖h‖dν`. -/
theorem birthRepresentation_iff : D.BirthRepresentation T h ↔
    StronglyMeasurable h ∧ ∫⁻ γ, ‖h γ‖ₑ ∂birthMeasure S < ⊤ ∧
    ∃ (v : Fin 3 → Point 3 → ℂ) (w : Fin 3 → Fin 3 → Point 3 → ℂ),
      (∀ i, along (P.smooth_frame i) T = ofFunction volume (openStrip 0 S) (v i)) ∧
      (∀ i k, along (P.smooth_frame i) (along (P.smooth_frame k) T) =
        ofFunction volume (openStrip 0 S) (w i k)) ∧
      ∀ (a b : ℝ) (Q : Set Space) (ha : Icc a b ⊆ Icc 0 S) (hQ : IsCompact Q) (i k : Fin 3),
        v i =ᵐ[P.volumeOn (Icc a b ×ˢ Q)] births
          (D.firstOn (isCompact_Icc.prod hQ) (prod_mono ha (subset_univ Q)) i) h ∧
        w i k =ᵐ[P.volumeOn (Icc a b ×ˢ Q)] births
          (D.secondOn (isCompact_Icc.prod hQ) (prod_mono ha (subset_univ Q)) i k) h := by
  constructor
  · intro H
    exact ⟨H.measurable,H.finite,D.birthFirst h,D.birthSecond h,H.first,H.second,
      fun a b Q ha hQ i k => D.birth_ae H.integrable _ _ i k⟩
  · rintro ⟨hm,hf,v,w,hv,hw,he⟩
    have hh : Integrable h (birthMeasure S) := ⟨hm.aestronglyMeasurable,hf⟩
    have hc (n : ℕ) : ∃ Q : Set Space, IsCompact Q ∧ Impulse.cylinder S n = Icc 0 S ×ˢ Q :=
      ⟨_,Impulse.cube_compact _,rfl⟩
    have hg (i k : Fin 3) :
        v i =ᵐ[P.vol] D.birthFirst h i ∧ w i k =ᵐ[P.vol] D.birthSecond h i k := by
      refine ⟨P.ae_vol fun n => ?_,P.ae_vol fun n => ?_⟩
      all_goals
        obtain ⟨Q,hQ,hn⟩ := hc n
        rw [hn]
        have h₁ := he 0 S Q Subset.rfl hQ i k
        have h₂ := D.birth_ae hh (isCompact_Icc.prod hQ)
          (prod_mono (Subset.refl (Icc 0 S)) (subset_univ Q)) i k
      · exact h₁.1.trans h₂.1.symm
      · exact h₁.2.trans h₂.2.symm
    have ho {f g : Point 3 → ℂ} (he : f =ᵐ[P.vol] g) : f =ᵐ[volume.restrict (openStrip 0 S)] g :=
      ae_mono (Measure.restrict_mono openStrip_subset le_rfl) ((P.ac_volumeOn Subset.rfl).ae_le he)
    refine ⟨hm,hf,fun i => ?_,fun i k => ?_⟩
    · rw [hv i]
      exact (Impulse.ofFunction_ae (ho (hg i i).1.symm)
        (P.locally_integrable fun L => (D.birth_square hh i i L).1)).symm
    · rw [hw i k]
      exact (Impulse.ofFunction_ae (ho (hg i k).2.symm)
        (P.locally_integrable fun L => (D.birth_square hh i k L).2)).symm

/-- The classes of the weak derivatives do not depend on the choice of representatives. -/
theorem BirthRepresentation.unique (H : D.BirthRepresentation T h) (i k : Fin 3)
    {v w : Point 3 → ℂ} (hv : ∀ L, MemLp v 2 (P.volumeOn (Impulse.cylinder S L)))
    (hw : ∀ L, MemLp w 2 (P.volumeOn (Impulse.cylinder S L)))
    (dv : along (P.smooth_frame i) T = ofFunction volume (openStrip 0 S) v)
    (dw : along (P.smooth_frame i) (along (P.smooth_frame k) T) =
      ofFunction volume (openStrip 0 S) w) :
    v =ᵐ[P.vol] D.birthFirst h i ∧ w =ᵐ[P.vol] D.birthSecond h i k :=
  ⟨local_unique hv (fun L => (D.birth_square H.integrable i k L).1) (dv.symm.trans (H.first i)),
    local_unique hw (fun L => (D.birth_square H.integrable i k L).2)
      (dw.symm.trans (H.second i k))⟩

/-- The first derivatives of a represented distribution have the second fields as weak gradient. -/
theorem BirthRepresentation.weak_gradient (H : D.BirthRepresentation T h) (k : Fin 3) :
    P.WeakGradient (D.birthFirst h k) fun i => D.birthSecond h i k where
  source L := by
    haveI := P.finite_volume (Impulse.cylinder_compact S L) (cylinder_strip L)
    exact (D.birth_square H.integrable k k L).1.mono_exponent one_le_two
  square i := fun L => (D.birth_square H.integrable i k L).2
  weak i := by rw [← H.first k,H.second i k]

/-- An almost everywhere strongly measurable family can be replaced by a strongly measurable one. -/
theorem BirthRepresentation.of_ae (hh : Integrable h (birthMeasure S))
    (h₁ : ∀ i, along (P.smooth_frame i) T = ofFunction volume (openStrip 0 S) (D.birthFirst h i))
    (h₂ : ∀ i k, along (P.smooth_frame i) (along (P.smooth_frame k) T) =
      ofFunction volume (openStrip 0 S) (D.birthSecond h i k)) :
    ∃ h', h =ᵐ[birthMeasure S] h' ∧ D.BirthRepresentation T h' := by
  have he := hh.1.ae_eq_mk
  refine ⟨hh.1.mk h,he,hh.1.stronglyMeasurable_mk,(hh.congr he).2,fun i => ?_,fun i k => ?_⟩
  · rw [h₁ i,birthFirst,birthFirst]
    exact congrArg (fun T => ofFunction volume (openStrip 0 S) (P.paste T))
      (funext fun L => births_congr _ he)
  · rw [h₂ i k,birthSecond,birthSecond]
    exact congrArg (fun T => ofFunction volume (openStrip 0 S) (P.paste T))
      (funext fun L => births_congr _ he)

/-- The costs of the births are integrable, with `∫b(h)dν ≤ √2∫‖h‖dν`. -/
theorem birth_budget (hh : Integrable h (birthMeasure S)) :
    Integrable (fun γ => D.budget (h γ)) (birthMeasure S) ∧
      ∫ γ, D.budget (h γ) ∂birthMeasure S ≤ √2 * ∫ γ, ‖h γ‖ ∂birthMeasure S := by
  have hi : Integrable (fun γ => D.budget (h γ)) (birthMeasure S) := by
    refine (hh.norm.const_mul √2).mono' (D.budget_continuous.comp_aestronglyMeasurable hh.1)
      (.of_forall fun γ => ?_)
    rw [Real.norm_of_nonneg (apply_nonneg D.budget _)]
    exact D.budget_le _
  refine ⟨hi,?_⟩
  rw [← integral_const_mul]
  exact integral_mono hi (hh.norm.const_mul _) fun γ => D.budget_le _

end AtomData

end Curvature.ProductSlab.FixedPhase
