import Curvature.Strategy.Bootstrap.Assumptions
import Curvature.Strategy.SignedFamily.Bounds
import Curvature.Strichartz.Parametrix.Joint

/-!
# The fixed phase family

For `st:low-reference:setting` (2) and (3). The pair of jointly smooth signed phases of a slab
restricted to the strips `{t ≥ s}`, with the birth times `0 ≤ s < T` and both signs, is a signed
phase family for the counting measure in the sign and the measure `δ₀ + ds` in the birth time. Its
section gradients and face measures are those of the phases on the full slab. The norms `𝔉_s` and
`𝔈_s` of a function on a prefix use the faces of the full family cut at the time `s` and the slices
of the prefix. They are the norms of the fixed-phase convention and of the fixed family on this
prefix, since a face cut at or before its birth does not contribute.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature

section Products

variable {E F G H K L M N Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace Θ] [ChartedSpace H M] [ChartedSpace K N]
    [ChartedSpace L Θ] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {A : ModelWithCorners ℝ G L}

/-- A smooth function on a product composed with a map of the first factor. -/
theorem SmoothScalar.comp_first {u : N × Θ → ℝ} (hu : SmoothScalar (J.prod A) u) {f : M → N}
    (hf : HasChartExtensions I J f) :
    SmoothScalar (I.prod A) (fun w : M × Θ => u (f w.1,w.2)) := by
  rintro ⟨p,θ⟩ ⟨a,c⟩ hp
  rw [extChartAt_prod] at hp
  have hb := mem_extChartAt_source (I := J) (f p)
  obtain ⟨φ,U,D⟩ := hf p a (f p) hp.1 hb
  obtain ⟨Z,V,R⟩ := hu (f p,θ) (f p,c) (by rw [extChartAt_prod]; exact ⟨hb,hp.2⟩)
  have hφ : ContDiffOn ℝ ∞ (fun y : E × G => (φ y.1,y.2)) (Prod.fst ⁻¹' U) :=
    (D.smooth.comp contDiff_fst.contDiffOn (mapsTo_preimage _ _)).prodMk contDiff_snd.contDiffOn
  have hm := R.mem
  have ha := R.agrees
  rw [extChartAt_prod] at hm ha
  refine ⟨fun y => Z (φ y.1,y.2),Prod.fst ⁻¹' U ∩ (fun y => (φ y.1,y.2)) ⁻¹' V,
    hφ.continuousOn.isOpen_inter_preimage (D.isOpen.preimage continuous_fst) R.isOpen,?_,
    R.smooth.comp (hφ.mono inter_subset_left) inter_subset_right,?_⟩
  · rw [extChartAt_prod]
    refine ⟨D.mem,?_⟩
    change (φ (extChartAt I a p),extChartAt A c θ) ∈ V
    rw [D.agrees p hp.1 D.mem]
    exact hm
  · rintro ⟨z,ν⟩ hz hd
    rw [extChartAt_prod] at hz hd ⊢
    have he : φ (extChartAt I a z) = extChartAt J (f p) (f z) := D.agrees z hz.1 hd.1
    have hv : (φ (extChartAt I a z),extChartAt A c ν) ∈ V := hd.2
    rw [he] at hv
    change Z (φ (extChartAt I a z),extChartAt A c ν) = u (f z,ν)
    rw [he]
    exact ha (f z,ν) ⟨D.mapsTo z hz.1 hd.1,hz.2⟩ hv

end Products

namespace Strategy

open Angular (Sphere)
open Coarea (slope)

local notation "A₄" => 𝓡∂ 4

universe u

/-- The face measure of a signed phase on a prefix is the restriction of the measure of the face on
the full slab. -/
theorem Slab.Signed.restrict_face {S : Slab.{u}} {σ : ℝ} {w : S.M → ℝ} (h : S.Signed σ w) {s : ℝ}
    (h₀ : 0 < s) (hs : s ≤ S.τ) (v : ℝ) :
    ((h.restrict h₀ hs).face v).map (S.inc h₀ hs) =
      (h.face v).restrict {p | S.t p ∈ Icc 0 s} := by
  have key : ∀ (m : MeasurableSpace (S.restrict h₀ hs).M) (_ : BorelSpace (S.restrict h₀ hs).M),
      ((h.restrict h₀ hs).face v).map (S.inc h₀ hs) =
        (h.face v).restrict {p | S.t p ∈ Icc 0 s} := by
    intro m hb
    obtain rfl : m = Subtype.instMeasurableSpace := hb.measurable_eq.trans
      (Subtype.borelSpace (α := S.M) (fun p => S.t p ∈ Icc 0 s)).measurable_eq.symm
    exact Coarea.SignedPhase.cut_face (S.cutting h₀ hs) S.maximal.space (S.window h₀ hs) h v
  exact key _ inferInstance

/-- There are two signs. -/
instance signFinite : Finite Sign := (Set.toFinite ({-1,1} : Set ℝ)).to_subtype

variable (S : Slab.{u})

/-- The index set `{±1} × [0,T)`. -/
abbrev FixedIndex := Sign × Ico (0:ℝ) S.τ

/-- The measure `δ₀ + ds` of the birth times. -/
def birthMeasure : Measure (Ico (0:ℝ) S.τ) :=
  (Measure.dirac (0:ℝ) + volume).comap Subtype.val

instance : IsFiniteMeasure (birthMeasure S) := by
  refine ⟨?_⟩
  rw [birthMeasure,(MeasurableEmbedding.subtype_coe measurableSet_Ico).comap_apply,image_univ,
    Subtype.range_coe,Measure.add_apply,Real.volume_Ico]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,ENNReal.ofReal_lt_top⟩

/-- The measure of the fixed family. -/
def fixedMeasure : Measure (FixedIndex S) := Measure.count.prod (birthMeasure S)

instance : IsFiniteMeasure (fixedMeasure S) :=
  inferInstanceAs (IsFiniteMeasure (Measure.count.prod (birthMeasure S)))

variable {S}

private theorem joint_measurable {f : Sign → S.M × Sphere → ℝ} (h : ∀ σ, Continuous (f σ)) :
    Measurable fun z : (FixedIndex S × Sphere) × S.M => f z.1.1.1 (z.2,z.1.2) := by
  have hf : Measurable fun y : Sign × (S.M × Sphere) => f y.1 y.2 :=
    measurable_from_prod_countable_right fun σ => (h σ).measurable
  exact hf.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

/-- The fixed phase family of a pair of signed phases. -/
def Phases.family (P : Phases S) (hS : S.τ ≤ 1) : SignedFamily (S.phaseSlab hS) (fixedMeasure S)
    where
  sigmaFinite := inferInstance
  birth γ := γ.2.val
  birth_mem γ := ⟨γ.2.property.1,γ.2.property.2.le⟩
  sign γ := γ.1
  measurable_birth := measurable_subtype_coe.comp measurable_snd
  measurable_sign := measurable_fst
  u γ θ p := P.u γ.1 (p,θ)
  smooth γ θ := (P.signed γ.1 θ).smooth_u
  measurable_u := (joint_measurable fun σ =>
    (Coarea.scalar_contMDiff (P.smooth σ)).continuous).comp measurable_subtype_coe
  measurable_derivative α := (joint_measurable (S := S)
    (f := fun σ w => mvfderiv A₄ (fun q => P.u σ (q,w.2)) w.1 (S.frame w.1 α)) fun σ =>
      (Coarea.scalar_contMDiff ((P.smooth σ).partial_field (S.smooth α))).continuous).comp
        measurable_subtype_coe
  positive γ θ p _ := P.positive γ.1 θ p
  signed γ θ p _ := P.equation γ.1 θ p

namespace Phases

variable (P : Phases S) (hS : S.τ ≤ 1) (γ : FixedIndex S) (θ : Sphere)

/-- The unit normal of the family is the one of the phase, with the sign. -/
theorem family_N (p : S.M) : (P.signed γ.1 θ).null.N p = γ.1.val • (P.family hS).N γ θ p := by
  rw [(P.signed γ.1 θ).null_N,div_eq_mul_inv,← smul_smul]
  rfl

theorem family_ell (p : S.M) : (P.family hS).ell γ θ p = (P.signed γ.1 θ).null.L p := by
  rw [(P.signed γ.1 θ).null_L,div_eq_mul_inv,← smul_smul]
  rfl

/-- The section gradients agree. -/
theorem family_angular (f : S.M → ℝ) (p : S.M) :
    (P.family hS).angularLength γ θ f p = (P.signed γ.1 θ).null.angularLength f p := by
  have h : (P.signed γ.1 θ).null.angular f p = (P.family hS).angular γ θ f p := by
    rw [Coarea.NullSetting.angular,P.family_N hS,map_smul,smul_eq_mul,smul_smul,mul_right_comm,
      (P.signed γ.1 θ).sign_sq,one_mul]
    rfl
  rw [Coarea.NullSetting.angularLength,h]
  rfl

/-- The face measure of the family is the restriction of the measure `n dt dA` of the level. -/
theorem family_measure (v : ℝ) : (P.family hS).faceMeasure γ θ v =
    ((P.signed γ.1 θ).face v).restrict {p | S.t p ∈ Icc γ.2.val S.τ} := by
  have h : (P.family hS).birth γ < S.τ := γ.2.property.2
  have hm : (P.family hS).faceMeasure γ θ v = _ := dif_pos h
  exact hm.trans (Coarea.SignedPhase.cut_face ((P.family hS).cutting h) S.maximal.space
    ((P.family hS).interval_subset h) (P.signed γ.1 θ) v)

/-- A supremum over the family of the full slab as a supremum over the signs and the windows. -/
theorem family_iSup (P : Phases S) (hS : S.τ ≤ 1) (f : Sign → Sphere → S.M → ℝ) :
    ⨆ (γ : FixedIndex S) (θ : Sphere) (v : ℝ),
        eLpNorm (f γ.1 θ) 2 ((P.family hS).faceMeasure γ θ v) =
      ⨆ (σ : Sign) (θ : Sphere) (v : ℝ) (r ∈ Ico 0 S.τ),
        eLpNorm (f σ θ) 2 (((P.signed σ θ).face v).restrict {p | S.t p ∈ Icc r S.τ}) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun γ => iSup_le fun θ => iSup_le fun v => ?_
    rw [P.family_measure hS]
    exact le_iSup_of_le γ.1 (le_iSup_of_le θ (le_iSup_of_le v
      (le_iSup₂_of_le γ.2.val γ.2.property le_rfl)))
  · refine iSup_le fun σ => iSup_le fun θ => iSup_le fun v => iSup₂_le fun r hr => ?_
    refine le_iSup_of_le ((σ,⟨r,hr⟩) : FixedIndex S) (le_iSup_of_le θ (le_iSup_of_le v ?_))
    rw [P.family_measure hS]

/-- The face norm of the fixed-phase convention is the one of the fixed family. -/
theorem family_tests (P : Phases S) (hS : S.τ ≤ 1) (φ : S.M → ℝ) :
    (fixedTests P.signed).angular φ = ⨆ (γ : FixedIndex S) (θ : Sphere) (v : ℝ),
      eLpNorm ((P.family hS).angularLength γ θ φ) 2 ((P.family hS).faceMeasure γ θ v) := by
  refine (P.family_iSup hS fun σ θ => (P.signed σ θ).null.angularLength φ).symm.trans ?_
  exact iSup_congr fun γ => iSup_congr fun θ => iSup_congr fun v =>
    congrArg (fun u => eLpNorm u 2 _) (funext fun p => (P.family_angular hS γ θ φ p).symm)

/-- The array `R(ℓ,·,·,·)` of the family and the array `R(·,·,·,ℓ)` of the slab have the same
length, by the exchange of pairs and the antisymmetries. -/
theorem family_curvature (p : S.M) : DivCurl.arrayNorm ((P.family hS).curvatureL γ θ p) =
    DivCurl.arrayNorm (S.RL p ((P.signed γ.1 θ).null.L p)) := by
  let e : Fin 4 × Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 × Fin 4 :=
    ⟨fun a => (a.2.1,a.2.2,a.1),fun a => (a.2.2,a.1,a.2.1),fun _ => rfl,fun _ => rfl⟩
  have h (a : Fin 4 × Fin 4 × Fin 4) : (P.family hS).curvatureL γ θ p a =
      -S.RL p ((P.signed γ.1 θ).null.L p) (e a) := by
    rw [← P.family_ell hS]
    exact (S.R_operator p _ _ _ _).2.trans
      (S.metric.toSmoothMetric.four_swap_last _ _ _ _)
  rw [DivCurl.arrayNorm,DivCurl.arrayNorm]
  refine congrArg Real.sqrt ((Finset.sum_congr rfl fun a _ => ?_).trans
    (Equiv.sum_comp e fun a => S.RL p ((P.signed γ.1 θ).null.L p) a ^ 2))
  rw [h,neg_sq]

/-- The curvature flux of the fixed-phase convention is the one of the fixed family. -/
theorem family_flux (P : Phases S) (hS : S.τ ≤ 1) :
    (fixedTests P.signed).flux = (P.family hS).flux (P.family hS).curvatureL := by
  refine (P.family_iSup hS fun σ θ p =>
    DivCurl.arrayNorm (S.RL p ((P.signed σ θ).null.L p))).symm.trans ?_
  refine iSup_congr fun γ => iSup_congr fun θ => iSup_congr fun v => ?_
  rw [Measure.restrict_univ]
  exact congrArg (fun u => eLpNorm u 2 _) (funext fun p => (P.family_curvature hS γ θ p).symm)

variable {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

/-- The restriction of a pair of phases to a prefix. -/
def restrict : Phases (S.restrict h₀ hs) where
  u σ w := P.u σ (S.inc h₀ hs w.1,w.2)
  smooth σ := (P.smooth σ).comp_first (S.inc_extensions h₀ hs)
  positive σ θ := ((P.signed σ θ).restrict h₀ hs).slope_pos
  equation σ θ := ((P.signed σ θ).restrict h₀ hs).signed

theorem restrict_fixed : P.fixed s h₀ hs = fixedTests (P.restrict h₀ hs).signed := rfl

/-- The part of a face of the full family in a prefix, as a measure on the prefix. -/
theorem prefix_measure (v : ℝ) :
    ((P.family hS).faceMeasure γ θ v).comap (S.inc h₀ hs) =
      (((P.restrict h₀ hs).signed γ.1 θ).face v).restrict
        {p | (S.restrict h₀ hs).t p ∈ Icc γ.2.val (S.restrict h₀ hs).τ} := by
  have hi : MeasurableEmbedding (S.inc h₀ hs) := (S.inc_embedding h₀ hs).measurableEmbedding
  have hm := (P.signed γ.1 θ).restrict_face h₀ hs v
  have hc : MeasurableSet {p | (S.restrict h₀ hs).t p ∈ Icc γ.2.val (S.restrict h₀ hs).τ} :=
    (isClosed_Icc.preimage (S.restrict h₀ hs).maximal.clock_smooth.continuous).measurableSet
  refine Measure.ext fun A hA => ?_
  have hA' : MeasurableSet (S.inc h₀ hs '' A) := hi.measurableSet_image.mpr hA
  have hB : MeasurableSet (S.inc h₀ hs ''
      (A ∩ {p | (S.restrict h₀ hs).t p ∈ Icc γ.2.val (S.restrict h₀ hs).τ})) :=
    hi.measurableSet_image.mpr (hA.inter hc)
  rw [hi.comap_apply,P.family_measure hS,Measure.restrict_apply hA',Measure.restrict_apply hA]
  have h₁ := hi.map_apply (((P.signed γ.1 θ).restrict h₀ hs).face v) (S.inc h₀ hs ''
    (A ∩ {p | (S.restrict h₀ hs).t p ∈ Icc γ.2.val (S.restrict h₀ hs).τ}))
  rw [hm,Measure.restrict_apply hB,preimage_image_eq _ (S.inc_injective h₀ hs)] at h₁
  refine Eq.trans (congrArg _ ?_) h₁
  ext p
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,ht⟩
    exact ⟨⟨q,⟨hq,ht.1,q.property.2⟩,rfl⟩,q.property⟩
  · rintro ⟨⟨q,hq,rfl⟩,-⟩
    exact ⟨⟨q,hq.1,rfl⟩,hq.2.1,hq.2.2.trans hs⟩

/-- `𝔉_s(φ)`: the largest `L²` norm of the section gradient on the faces of the family of the full
slab, cut at the time `s`. The argument is a function on the prefix. -/
def sliceFlux (φ : (S.restrict h₀ hs).M → ℝ) : ℝ≥0∞ :=
  ⨆ (γ : FixedIndex S) (θ : Sphere) (v : ℝ),
    eLpNorm (((P.restrict h₀ hs).signed γ.1 θ).null.angularLength φ) 2
      (((P.family hS).faceMeasure γ θ v).comap (S.inc h₀ hs))

/-- `𝔈_s(φ)`: the largest norm `‖(e_j φ)‖₂` on the slices of the prefix. -/
def sliceEnergy (_P : Phases S) (φ : (S.restrict h₀ hs).M → ℝ) : ℝ≥0∞ :=
  ⨆ r ∈ Icc 0 s, (S.restrict h₀ hs).slice 2
    ((S.restrict h₀ hs).len ((S.restrict h₀ hs).grad fun _ : Unit => φ)) r

/-- A face cut at or before its birth does not contribute. -/
theorem flux_late (h : s ≤ γ.2.val) (v : ℝ) (φ : (S.restrict h₀ hs).M → ℝ) :
    eLpNorm φ 2 (((P.family hS).faceMeasure γ θ v).comap (S.inc h₀ hs)) = 0 := by
  have hz : ((P.restrict h₀ hs).signed γ.1 θ).face v
      {p | (S.restrict h₀ hs).t p ∈ Icc γ.2.val (S.restrict h₀ hs).τ} = 0 :=
    measure_mono_null (fun p hp => hp.2.antisymm (h.trans hp.1))
      (((P.restrict h₀ hs).signed γ.1 θ).face_time v s)
  rw [P.prefix_measure hS,Measure.restrict_eq_zero.mpr hz,eLpNorm_measure_zero]

/-- The norm `𝔉_s` is the face norm of the fixed-phase convention on the prefix. -/
theorem sliceFlux_eq (φ : (S.restrict h₀ hs).M → ℝ) :
    P.sliceFlux hS h₀ hs φ = (P.fixed s h₀ hs).angular φ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun γ => iSup_le fun θ => iSup_le fun v => ?_
    rcases le_or_gt s γ.2.val with h | h
    · rw [P.flux_late hS γ θ h₀ hs h]
      exact zero_le
    · rw [P.prefix_measure hS]
      exact le_iSup_of_le γ.1 (le_iSup_of_le θ (le_iSup_of_le v
        (le_iSup₂_of_le γ.2.val ⟨γ.2.property.1,h⟩ le_rfl)))
  · refine iSup_le fun σ => iSup_le fun θ => iSup_le fun v => iSup₂_le fun r hr => ?_
    have hr' : r ∈ Ico 0 s := hr
    refine le_iSup_of_le ((σ,⟨r,hr'.1,hr'.2.trans_le hs⟩) : FixedIndex S)
      (le_iSup_of_le θ (le_iSup_of_le v ?_))
    rw [P.prefix_measure hS]
    exact le_rfl

/-- The norm `𝔉_s` is the one of the fixed family of the prefix. -/
theorem sliceFlux_prefix (φ : (S.restrict h₀ hs).M → ℝ) : P.sliceFlux hS h₀ hs φ =
    ⨆ (γ : FixedIndex (S.restrict h₀ hs)) (θ : Sphere) (v : ℝ),
      eLpNorm (((P.restrict h₀ hs).family (hs.trans hS)).angularLength γ θ φ) 2
        (((P.restrict h₀ hs).family (hs.trans hS)).faceMeasure γ θ v) :=
  (P.sliceFlux_eq hS h₀ hs φ).trans ((P.restrict h₀ hs).family_tests (hs.trans hS) φ)

theorem sliceEnergy_eq (φ : (S.restrict h₀ hs).M → ℝ) :
    P.sliceEnergy h₀ hs φ = (P.fixed s h₀ hs).energy φ := rfl

/-- For a function on the full slab the norm is computed on the parts of the faces of the full
family with times at most `s`. -/
theorem sliceFlux_full {f : S.M → ℝ} (hf : SmoothScalar A₄ f) :
    P.sliceFlux hS h₀ hs (f ∘ S.inc h₀ hs) = ⨆ (γ : FixedIndex S) (θ : Sphere) (v : ℝ),
      eLpNorm ((P.family hS).angularLength γ θ f) 2
        (((P.family hS).faceMeasure γ θ v).restrict (S.cut s)) := by
  have hi : MeasurableEmbedding (S.inc h₀ hs) := (S.inc_embedding h₀ hs).measurableEmbedding
  refine iSup_congr fun γ => iSup_congr fun θ => iSup_congr fun v => ?_
  have ha : ((P.restrict h₀ hs).signed γ.1 θ).null.angularLength (f ∘ S.inc h₀ hs) =
      (P.family hS).angularLength γ θ f ∘ S.inc h₀ hs := funext fun p =>
    ((P.signed γ.1 θ).null.cut_angularLength (S.cutting h₀ hs) S.maximal.space (S.window h₀ hs)
      hf.mdifferentiable p).trans (P.family_angular hS γ θ f _).symm
  rw [ha,← S.inc_range h₀ hs,← hi.map_comap]
  exact (hi.eLpNorm_map_measure).symm

/-- The slice norm of a function on the full slab. -/
theorem sliceEnergy_full {f : S.M → ℝ} (hf : SmoothScalar A₄ f) :
    P.sliceEnergy h₀ hs (f ∘ S.inc h₀ hs) =
      ⨆ r ∈ Icc 0 s, S.slice 2 (S.len (S.grad fun _ : Unit => f)) r := by
  have hg : (S.restrict h₀ hs).grad (fun _ : Unit => f ∘ S.inc h₀ hs) =
      fun a => S.grad (fun _ : Unit => f) a ∘ S.inc h₀ hs :=
    funext (S.restrict_grad h₀ hs fun _ => hf)
  refine iSup_congr fun r => iSup_congr fun hr => ?_
  rw [hg,Slab.restrict_len,Slab.restrict_slice h₀ hs _ _ hr]

end Phases
end Strategy
end Curvature
