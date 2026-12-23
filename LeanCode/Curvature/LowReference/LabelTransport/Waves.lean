import Curvature.LowReference.LabelTransport.CapLabels
import Curvature.LowReference.LabelTransport.MemberMap
import Curvature.LowReference.LabelTransport.Result
import Curvature.LowReference.UnitBudgets.Result

/-!
# The families of the intrinsic budgets on the export

For Lemma `st:fd180-6:transport`, as used in `st:a21-terminal-packet:actual`. The families of
`st:a25-short-atoms:wave` on the full interval of the normalized member are indexed by
`{±1} ⊔ ({±1} × [0,1])`, with the points `inl σ` and `inr (σ,s)`. This is the label space of
Definition `st:fd180-6:labels`, and under the identification of the labels and of the points
`(t,x) ↦ X(t,x)` the differentiated identity of the wave theorem is the hypothesis of
`st:fd180-6:transport`. Thus for every word and every mixed entry of the potential and for both
clocks one coefficient on the labels of the export represents the entry of the export. Its spectral
representative vanishes at the origin and its budget is the one of the family of the member.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.LowReference.LabelTransport

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold
attribute [local instance] Time.Domain.charts Time.Domain.manifold

open Angular (Sphere σ)
open Atoms.Radial (W product transform)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference (whole)
open LowReference.ExportTransfer (Member)
open LowReference.Selected (BufferNumbers SelectedProduct SignedDatum)
open NormalRecord (PrefixParameters)
open Optical.Lapse (slab)
open Optical.NormalizedPhase.Interval
open ProductSlab (Window leftOf)
open ProductSlab.FixedPhase (capBirth capLabels capSign)
open Recovery.AtomData (EntryIndex windowOf)
open Recovery.Budgets (EntryFamilies PrefixConstants PrefixDatum ReferenceProduct)
open Registration (UnitCoefficient)
open Registration.Prefix (Labels.Γ Labels.sources Labels.spectral Labels.time Labels.ν)
open Terminal (InputChoices PreparedInput)

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₄" => 𝓡∂ 4

universe u

section Member

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c} {p : Parameters B}
  {P : InputChoices p} {N : BufferNumbers} {D₁ : PreparedInput P}
  {R : SelectedProduct.{u} N D₁ 1}

/-- The phases of the reference product D are the phases of the selected product R in the original
labels. -/
def SamePhases (R : SelectedProduct.{u} N D₁ 1) (D : ReferenceProduct 1) : Prop :=
  ∀ (τ : Strategy.Sign) (θ : Sphere), ∀ z ∈ slab 1,
    D.phases.u τ (z.1,z.2,θ) = R.spacePhases.u τ (R.F z,θ)

section Wave

variable {D : ReferenceProduct 1} (h : Member R D.framed D.entries) (hφ : SamePhases R D)

include hφ in
theorem member_phase (τ : Strategy.Sign) (θ : Sphere) : D.wave.phi D.wave.full τ θ =
    (fun p => R.spacePhases.u τ (p,θ)) ∘ memberPoint R D :=
  funext fun q => hφ τ θ _ (mem_slab q)

variable (I : Window 1) (ha : I.a = 0) (hb : I.b = 1)

include h hφ

/-- The integrands of the two identities agree at corresponding points and labels. -/
theorem member_branch (G : (capLabels I).Γ × (Sphere × ℝ) → ℂ) (μ : Fin 4)
    (q : D.wave.full.J × X) (z : Labels.Γ × Sphere) :
    branch R (fun x => G (toCap I ha hb x.1,x.2)) μ (memberPoint R D q) z =
      D.wave.branch I G μ q (toCap I ha hb z.1,z.2) := by
  have hm : (Labels.time z.1).val ≤ R.t (memberPoint R D q) ↔
      capBirth I (toCap I ha hb z.1) ≤ q.1.val ∧ q.1.val ≤ I.b := by
    rw [memberPoint_time,toCap_birth,hb]
    exact ⟨fun h => ⟨h,q.1.property.2⟩,fun h => h.1⟩
  have hs : SmoothScalar A₄ fun p => R.spacePhases.u (signOf z.1) (p,z.2) :=
    (R.spacePhases.signed (signOf z.1) z.2).smooth_u
  have h₁ := congrFun (member_phase hφ (signOf z.1) z.2) q
  have h₂ : Connection.D A ((D.wave.setting D.wave.full).e μ)
      (D.wave.phi D.wave.full (signOf z.1) z.2) q = Connection.D A₄ (R.slab.setting.e μ)
        (fun p => R.spacePhases.u (signOf z.1) (p,z.2)) (memberPoint R D q) := by
    rw [member_phase hφ (signOf z.1) z.2]
    exact member_derivative h hs μ q
  rw [branch,ProductSlab.Data.branch,toCap_sign,h₁,h₂]
  exact if_congr hm rfl rfl

omit h hφ in
/-- The change of the labels in the integral over the labels and the angles -/
theorem label_integral {F : (capLabels I).Γ × Sphere → ℂ}
    (hF : Integrable F ((capLabels I).ν.prod σ)) :
    Integrable (fun z : Labels.Γ × Sphere => F (toCap I ha hb z.1,z.2)) (Labels.ν.prod σ) ∧
      ∫ γ, ∫ θ, F (toCap I ha hb γ,θ) ∂σ ∂Labels.ν = ∫ γ, ∫ θ, F (γ,θ) ∂σ ∂(capLabels I).ν := by
  have he := toCap_preserving I ha hb
  constructor
  · exact ((he.prod (.id σ)).integrable_comp hF.aestronglyMeasurable).mpr hF
  · exact he.integral_comp (toCap I ha hb).measurableEmbedding fun γ => ∫ θ, F (γ,θ) ∂σ

/-- The differentiated identity on the wave product is the identity on the slab. -/
theorem member_identity {V : R.M → ℝ} (hV : SmoothScalar A₄ V)
    {G : (capLabels I).Γ × (Sphere × ℝ) → ℂ}
    (hp : ∀ᵐ q ∂(D.wave.vol D.wave.full).restrict {q | q.1.val ∈ Icc I.a I.b}, ∀ μ : Fin 4,
      Integrable (D.wave.branch I G μ q) ((capLabels I).ν.prod σ) ∧
      (Connection.D A ((D.wave.setting D.wave.full).e μ) (V ∘ memberPoint R D) q : ℂ) =
        ∫ γ, ∫ θ, D.wave.branch I G μ q (γ,θ) ∂σ ∂(capLabels I).ν) (μ : Fin 4) :
    ∀ᵐ p ∂R.slab.dM,
      Integrable (branch R (fun x => G (toCap I ha hb x.1,x.2)) μ p) (Labels.ν.prod σ) ∧
      (Connection.D A₄ (R.slab.e μ) V p : ℂ) =
        ∫ γ, ∫ θ, branch R (fun x => G (toCap I ha hb x.1,x.2)) μ p (γ,θ) ∂σ ∂Labels.ν := by
  letI : MeasurableSpace R.M := borel R.M
  haveI : BorelSpace R.M := ⟨rfl⟩
  have hm : MeasurableEmbedding (memberPoint R D) := by
    have hr : range (memberPoint R D) = univ := eq_univ_of_forall fun p =>
      ⟨(⟨R.t p,(R.product_identities.1 p).1⟩,R.labelMap p),(R.product_identities.1 p).2⟩
    exact (Optical.Lapse.Labels.map_embedding (member_product R)).measurableEmbedding
      (hr ▸ MeasurableSet.univ)
  have hu : (D.wave.vol D.wave.full).restrict {q | q.1.val ∈ Icc I.a I.b} =
      D.wave.vol D.wave.full := by
    refine Measure.restrict_eq_self_of_ae_mem (.of_forall fun q => ?_)
    change q.1.val ∈ Icc I.a I.b
    rw [ha,hb]
    exact q.1.property
  rw [hu] at hp
  have hv : (R.slab.dM : Measure R.M) = (D.wave.vol D.wave.full).map (memberPoint R D) :=
    (member_volume h).symm
  refine Eventually.filter_mono (congrArg ae hv).le (hm.ae_map_iff.mpr ?_)
  filter_upwards [hp] with q hq
  have hb' : branch R (fun x => G (toCap I ha hb x.1,x.2)) μ (memberPoint R D q) =
      fun z => D.wave.branch I G μ q (toCap I ha hb z.1,z.2) :=
    funext (member_branch h hφ I ha hb G μ q)
  obtain ⟨h₁,h₂⟩ := label_integral I ha hb (hq μ).1
  rw [hb']
  exact ⟨h₁,((congrArg Complex.ofReal (member_derivative h hV μ q)).symm.trans (hq μ).2).trans
    h₂.symm⟩

/-- The wave theorem on the member gives the hypothesis of `st:fd180-6:transport` for a function V
on the slab. -/
theorem member_wave {f : (capLabels I).Γ → W} (hf : Integrable f (capLabels I).ν)
    (hs : StronglyMeasurable f) {V : R.M → ℝ} (hV : SmoothScalar A₄ V)
    {G : (capLabels I).Γ × (Sphere × ℝ) → ℂ} (hG : Measurable G)
    (hr : ∀ᵐ γ ∂(capLabels I).ν, transform (f γ) =ᵐ[product] fun x => G (γ,x))
    (hp : ∀ᵐ q ∂(D.wave.vol D.wave.full).restrict {q | q.1.val ∈ Icc I.a I.b}, ∀ μ : Fin 4,
      Integrable (D.wave.branch I G μ q) ((capLabels I).ν.prod σ) ∧
      (Connection.D A ((D.wave.setting D.wave.full).e μ) (V ∘ memberPoint R D) q : ℂ) =
        ∫ γ, ∫ θ, D.wave.branch I G μ q (γ,θ) ∂σ ∂(capLabels I).ν) :
    WaveIdentity R (fun γ => f (toCap I ha hb γ)) V where
  strong := hs.comp_measurable (toCap I ha hb).measurable
  finite := ((toCap_preserving I ha hb).lintegral_comp hs.enorm).trans_lt hf.2
  identity := by
    let r (γ : (capLabels I).Γ) : Prop := transform (f γ) =ᵐ[product] fun x => G (γ,x)
    have h₀ : ∀ᵐ γ ∂(capLabels I).ν, r γ := hr
    have h₁ : ∀ᵐ γ ∂Labels.ν, r (toCap I ha hb γ) :=
      (toCap_preserving I ha hb).quasiMeasurePreserving.tendsto_ae.eventually h₀
    exact ⟨fun x => G (toCap I ha hb x.1,x.2),hG.comp
      (((toCap I ha hb).measurable.comp measurable_fst).prodMk measurable_snd),h₁,
        member_identity h hφ I ha hb hV hp⟩

end Wave

/-- **Lemma** `st:fd180-6:transport` for the families of the wave theorem on `[0,1]`. If a datum of
`st:fd179-1:prefix` on `[0,1]` is the normalized member of R, then for every word, every mixed entry
and both clocks one coefficient on the labels of the export represents the entry of the export. Its
spectral representative vanishes at the origin and its budget is the one of the wave family. -/
theorem transport_member {κ : PrefixConstants} {D : PrefixDatum.{0} κ 1}
    (h : Member R D.framed D.entries) (hφ : SamePhases R D.toReferenceProduct)
    (E : EntryFamilies D) (b : Bool) {j : ℕ} (a : EntryIndex j) :
    ∃ Q : UnitCoefficient (Labels.sources (R.exportedPhases b)),
      Q.Represents (entry (R.exported b) a.1 a.2.1 a.2.2.1 a.2.2.2) ∧
      (∀ γ, Q.f (γ,0) = 0) ∧ Q.c.budget = ENNReal.ofReal (D.short.data.signedBudget
        (windowOf (whole D.framed) zero_lt_one)
          (leftOf (windowOf (whole D.framed) zero_lt_one) (E.y j a))
            ((E.versions j).G (whole D.framed) zero_lt_one a)) := by
  have hg := (E.versions j).strong (whole D.framed) zero_lt_one a
  have he := (E.versions j).agrees (whole D.framed) zero_lt_one a
  have hC := D.short.data.capSeries _ _ hg he
  obtain ⟨G,hG,hr⟩ := Recovery.SignedData.exists_representative hC.measurable
  have hr' := hr.mono fun γ h => h.symm
  have k := ((E.entry j a).formula hg he hG hr').pointwise
  rw [member_entry h a.1 a.2.1 a.2.2.1 a.2.2.2] at k
  have hw := member_wave h hφ _ rfl rfl hC.integrable hC.measurable
    (productEntry_smooth R a.1 a.2.1 a.2.2.1 a.2.2.2) hG hr' k
  obtain ⟨F,hF,hf⟩ := Labels.spectral hw.strong
  obtain ⟨Q,hQ,hR,-⟩ := transport R b a.1 a.2.1 a.2.2.1 a.2.2.2 hw hF fun γ =>
    ⟨(hf γ).1,(hf γ).2.1⟩
  refine ⟨Q,hR,hQ.zero,hQ.budget.trans ?_⟩
  refine ((toCap_preserving _ rfl rfl).lintegral_comp hC.measurable.enorm).trans ?_
  exact (ofReal_integral_norm_eq_lintegral_enorm hC.integrable).symm

end Member

section Record

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c} {p : Parameters B}
  {P : PrefixParameters p} (h : P.Admissible.{u}) {η₀ : ℝ} {hη : η₀ ∈ Ioc (0:ℝ) 1}
  {Y : SignedDatum B (h.signedNumbers hη)} (hδ : max Y.η Y.β ≤ P.δpre)
  {hY : Y.Prepared P.common.cap.input} (V : Y.ProvisionalProduct.{u} hY 1)

/-- The reference product of the normal record of a provisional product of length one is the
normalized member of the selected product, for all admissible parameters. -/
theorem reference_member : Member V.product (h.normalRecord hδ V).reference.framed
    (h.normalRecord hδ V).reference.entries := by
  obtain ⟨-,-,-,-,hB,hF,hp⟩ := (h.normal_geometry hδ V).product
  have hq := (h.normalRecord hδ V).jetData.framedProduct_labels
  refine ⟨⟨le_rfl,fun z hz => (hq.n hz).trans (hp.n hz),fun z hz => (hq.g hz).trans (hp.g hz),
    fun μ z hz => (hq.e μ hz).trans (hp.e μ hz)⟩,fun z hz l => ?_⟩
  have h₁ : (h.normalRecord hδ V).reference.entries.B l
      ((h.normalRecord hδ V).reference.framed.point z) =
        Connection.lower ((h.normalRecord hδ V).potentialMatrix l z) :=
    congrArg (fun y => Connection.lower ((h.normalRecord hδ V).potentialMatrix l y))
      ((h.normalRecord hδ V).reference.framed.map_point hz.1 z.2)
  have h₂ (q : Strategy.Pair) : (h.normalRecord hδ V).B (l,q) ((h.normalRecord hδ V).product z) =
      V.product.B (l,q) (V.product.F z) :=
    (congrFun (congrFun hB (l,q)) _).trans (congrArg (V.product.B (l,q)) (hF z hz))
  refine h₁.trans (Matrix.ext fun α β => ?_)
  exact congrArg (fun U : Strategy.Pair → ℝ => Connection.sign α * Strategy.Slab.skew U α β)
    (funext h₂)

/-- The phases of the normal record of a provisional product are the phases of the product. -/
theorem reference_phases : SamePhases V.product (h.normalRecord hδ V).reference := by
  obtain ⟨-,-,-,-,-,hF,-⟩ := (h.normal_geometry hδ V).product
  exact fun τ θ z hz => congrArg (fun q => V.product.spacePhases.u τ (q,θ)) (hF z hz)

/-- **Lemma** `st:fd180-6:transport` for the families of `st:fd180-6:budgets`. The datum D of
`st:fd179-1:prefix` has the reference product of the normal record of a provisional product V of
length one. For every word, every mixed entry of the potential and both clocks one coefficient on
the labels of the export of V represents the entry of the export, with a representative which
vanishes at the origin and with the budget of the family of the entry of D. -/
theorem transport_families {κ : PrefixConstants} {D : PrefixDatum.{0} κ 1}
    (hD : D.toReferenceProduct = (h.normalRecord hδ V).reference) (E : EntryFamilies D)
    (b : Bool) {j : ℕ} (a : EntryIndex j) :
    ∃ Q : UnitCoefficient (Labels.sources (V.product.exportedPhases b)),
      Q.Represents (entry (V.product.exported b) a.1 a.2.1 a.2.2.1 a.2.2.2) ∧
      (∀ γ, Q.f (γ,0) = 0) ∧ Q.c.budget = ENNReal.ofReal (D.short.data.signedBudget
        (windowOf (whole D.framed) zero_lt_one)
          (leftOf (windowOf (whole D.framed) zero_lt_one) (E.y j a))
            ((E.versions j).G (whole D.framed) zero_lt_one a)) := by
  have key (D' : ReferenceProduct 1) (hD' : D' = (h.normalRecord hδ V).reference) :
      Member V.product D'.framed D'.entries ∧ SamePhases V.product D' := by
    subst hD'
    exact ⟨reference_member h hδ V,reference_phases h hδ V⟩
  exact transport_member (key _ hD).1 (key _ hD).2 E b a

end Record

end Curvature.LowReference.LabelTransport
