import Curvature.Aggregation.PrefixHeat.FaceTerms
import Curvature.Aggregation.PrefixHeat.Region

/-!
# The face input of the signed prefixes

For Lemma `st:fd147-3:cut-heat`, step 2. On sufficiently small data of `D₀` every signed prefix with
the transported graphs has the ordinary and differentiated face data at one constant `K_f` and
`R_aff = 3/2`. The constant depends on the parameters of `D₀` and on the constants of the face
records, and precedes the threshold, the aperture, the comparison constant of the prefix, the
multipliers and the product.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.Buffer (ordinaryLength)
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The output cutoff of the base choices has a bound of its coordinate `C²` norm. -/
theorem BaseChoices.exists_C2_bound (C : BaseChoices p) :
    ∃ B : ℝ, 1 ≤ B ∧ coordinateC2 C.χ₀ ≤ ENNReal.ofReal B :=
  (C.signedChoices le_rfl ⟨1/8,1,1,1/4,1,⟨by norm_num,le_rfl⟩,⟨one_pos,le_rfl⟩,le_rfl,
    ⟨by norm_num,le_rfl⟩,le_rfl⟩).exists_C2_bound

/-- The length `|∇N|` of a signed prefix is the one of `u_-`. -/
theorem Base.signed_slope {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C μ ε) {Λ K : ℝ} {h : UniformDatum X.T Λ} (L : LabelCharts h) (hK : 2 ≤ K)
    (H : ∀ θ, (L.graphChart minus θ).Comparison K) (hη : X.record.q.η ∈ Ioc (0:ℝ) (1/64))
    (hb : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ, |X.defect q θ| ≤ 1/64/2)
    {κ : CapConstants} (s : ∀ j, CapSystem κ j) (σ : Sign) {q : Event} (hq : q.1 ∈ Icc 0 X.S)
    (θ : Sphere) : (X.signedPrefix L hK H hη hb s σ).normalSlope q θ =
      ordinaryLength X.phase θ .gradN q := by
  refine Eq.trans ?_ ((X.same_phase σ).ordinaryLength hq θ .gradN)
  refine congrArg (fun F => PhaseSlab.size X.T.slab q (two F))
    (ContinuousLinearMap.ext fun Y => ContinuousLinearMap.ext fun Z => ?_)
  change X.T.slab.slice q (PhaseSlab.covE X.T.slab q
      (fun q => PhaseSlab.normal (increasing X.T σ) q θ) ((0:ℝ),Y.2)) Z.2 =
    PhaseSlab.observer X.T.slab q ((0:ℝ),PhaseSlab.covE X.T.slab q
      (fun q => PhaseSlab.normal (increasing X.T σ) q θ) ((0:ℝ),Y.2)) Z
  rw [PhaseSlab.observer_split X.T.slab hq]
  ring

section Input
variable {C : DomainChoices p} {CA : ℝ} {k : RecordConstants} {Kg : ℝ} {μ : Multipliers C.low}
    {ε : ℝ} {X : Base.{u} C.toBaseChoices μ ε} {D : Domain C X}

/-- The null lapse satisfies `|b-1| ≤ κ/2` below the threshold of the optical lemma. -/
theorem OpticalEstimates.near (E : OpticalEstimates C CA k Kg X D) {q : Event}
    (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) : |X.defect q θ| ≤ 1/64/2 := by
  have h₁ := D.minus_scalars hq θ
  have h₂ := abs_nonneg (PhaseSlab.tau X.phase q θ)
  have h₃ := E.size.1
  have h₄ := E.size.2
  linarith

/-- The constant `K_f` of the face input for the constants k of the face records and bounds of the
region and of the cutoff. -/
def faceCost (C : DomainChoices p) (k : RecordConstants) (Kr Kc : ℝ) : ℝ :=
  2 + (7 * k.ordinary + k.initial + 2 * k.lapse + 32) + C.Cbr + Kr + Kc

theorem faceCost_ge (C : DomainChoices p) (k : RecordConstants) {Kr Kc : ℝ} (hr : 1 ≤ Kr)
    (hc : 1 ≤ Kc) : 2 ≤ faceCost C k Kr Kc ∧ 2 * k.ordinary + k.initial ≤ faceCost C k Kr Kc ∧
      k.ordinary ≤ faceCost C k Kr Kc ∧ 2 * k.lapse ≤ faceCost C k Kr Kc ∧
      C.Cbr ≤ faceCost C k Kr Kc ∧ 5 * k.ordinary + 32 ≤ faceCost C k Kr Kc ∧
      Kr ≤ faceCost C k Kr Kc ∧ Kc ≤ faceCost C k Kr Kc := by
  have h₁ := k.one_ordinary
  have h₂ := k.one_initial
  have h₃ := k.one_lapse
  have h₄ := C.one_le_Cbr
  unfold faceCost
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

variable (E : OpticalEstimates C CA k Kg X D) {K : ℝ} (hK : 2 ≤ K)
    (H : ∀ θ, (D.labels.toLabelCharts.graphChart minus θ).Comparison K)
    (hη : X.record.q.η ∈ Ioc (0:ℝ) (1/64))
    (hb : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ, |X.defect q θ| ≤ 1/64/2)
    {κ : CapConstants} (s : ∀ j, CapSystem κ j) (σ : Sign) {Kr Kc : ℝ}
include E

/-- **Definition** `st:fm136-4:face-input` holds for the signed prefix, with `R_aff = 3/2`. -/
theorem OpticalEstimates.faceInput (hr : 1 ≤ Kr) (hc : 1 ≤ Kc)
    (hR : ∀ t ∈ Icc 0 X.S, ∀ x : Space, C.R ≤ ‖x‖ → ∀ θ : Sphere,
      metricSlope X.T.slab (t,x) + ordinaryLength X.phase θ .gradN (t,x) ≤ Kr)
    (hχ : coordinateC2 C.χ₀ ≤ ENNReal.ofReal Kc) :
    (X.signedPrefix D.labels.toLabelCharts hK H hη hb s σ).FaceInput (faceCost C k Kr Kc)
      (3/2) := by
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈⟩ := faceCost_ge C k hr hc
  have he {a : ℝ} (ha : a ≤ faceCost C k Kr Kc) : ENNReal.ofReal (a * X.record.q.η) ≤
      ENNReal.ofReal (faceCost C k Kr Kc * X.record.q.η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha hη.1.le)
  exact {
    one_le := one_le_two.trans g₁
    one_le_aff := by norm_num
    affine := fun x θ hx => by
      have h₁ : (increasing X.T σ).phase θ (0,x) = X.T.u minus (0,x,θ) :=
        X.increasing_eq σ (q := (0,x)) ⟨le_rfl,X.T.pos.le⟩ θ
      exact h₁.trans ((X.caps x θ).1.trans ((X.caps x θ).2.2.2 (.inl hx.le)))
    compared := X.slab_compared g₁
    label := fun θ t ht z w => ((X.signedCharts D.labels.toLabelCharts
      (fun θ => (E.comparison minus θ).1.mono two_pos g₁) σ).chart θ).label t ht z w
    first := fun F v θ => (E.first hK H hη hb s σ v θ F).trans (he g₂)
    rays := fun v θ => (E.signed_rays hK H hη hb s σ v θ).trans (he g₃)
    lapse := fun v θ => (E.signed_lapse hK H hη hb s σ v θ).trans (he g₄)
    traces := fun v θ => (E.signed_traces hK H hη hb s σ v θ).trans (he g₅)
    region := fun t ht x hx _ θ => by
      have hx' : C.R ≤ ‖x‖ := C.radii.2.2.1.2.1.trans_le hx
      rw [X.signed_slope D.labels.toLabelCharts hK H hη hb s σ (q := (t,x)) ht θ]
      exact (hR t ht x hx' θ).trans g₇
    cutoff := hχ.trans (ENNReal.ofReal_le_ofReal g₈)
    curvature := fun v θ => (E.signed_curvature hK H hη hb s σ v θ).trans (he g₆) }

end Input

/-- The face input of `st:fd147-3:cut-heat`. The constant `K_f` and the threshold follow the
parameters of `D₀`. They serve every chart comparison `K ≥ K_f`, all cap constants with their
systems and both increasing branches. -/
theorem exists_faceInput (C : DomainChoices p) : ∃ Kf : ℝ, 2 ≤ Kf ∧
    C.Small fun {μ ε} (X : Base.{u} C.toBaseChoices μ ε) D =>
      ∀ {K : ℝ} (hK : 1 ≤ K), Kf ≤ K → ∀ {κ : CapConstants} (s : ∀ j, CapSystem κ j) (σ : Sign),
        ∃ Z : SignedPrefix (C.signedChoices hK κ) X.S X.record.q.η,
          X.IsSigned D.labels.toLabelCharts hK s σ Z ∧ Z.FaceInput Kf (3/2) := by
  obtain ⟨εA,CA,hA⟩ :=
    Strategy.Provisional.exists_angularWitness C.low.choices.toPreparation
  obtain ⟨q,-⟩ := Heat.Profiles.exists_order 2 le_rfl
  obtain ⟨k,Kg,-,-,-,-,-,η₁,h₁,hE⟩ := optical_charts.{u} C hA q
  obtain ⟨Kr,hr,hR⟩ := exists_region_bound.{u} C.toBaseChoices
  obtain ⟨Kc,hc,hχ⟩ := C.toBaseChoices.exists_C2_bound
  have hf := (faceCost_ge C k hr hc).1
  refine ⟨faceCost C k Kr Kc,hf,min η₁ (min 1 C.ηext),
    ⟨lt_min h₁.1 (lt_min one_pos C.ext_thresholds.1),(min_le_left _ _).trans h₁.2⟩,?_⟩
  intro μ ε X D hX K hK hKf κ s σ
  have E := hE X D (hX.trans (min_le_left _ _))
  have hη : X.record.q.η ∈ Ioc (0:ℝ) (1/64) :=
    ⟨(Domain.size_mem (X := X)).1,(hX.trans (min_le_left _ _)).trans h₁.2⟩
  have hK' := hf.trans hKf
  have H (θ : Sphere) := (E.comparison minus θ).1.mono two_pos hK'
  exact ⟨X.signedPrefix D.labels.toLabelCharts hK' H hη (fun q hq θ => E.near hq θ) s σ,
    X.signedPrefix_isSigned D.labels.toLabelCharts D.plane hK' H hη _ s σ,
    E.faceInput hK' H hη _ s σ hr hc (hR X (hX.trans (min_le_right _ _))) hχ⟩

end Curvature.Aggregation.PrefixData
