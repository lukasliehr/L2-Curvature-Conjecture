import Curvature.Strategy.FaceRecords.Inputs
import Curvature.Strategy.PrefixInputs.Result

/-!
# The guarantees of the fixed thresholds

For `st:fd180-5:choices`. The definition fixes the threshold `a_q` of `st:fd152-4:prefix-inputs`,
the threshold `a_f` and the constants of `st:fd152-4:face-inputs` at the distortion bound one, and
the numbers `d_ext`, `m_ext` of `st:fd152-4:reference-exterior`. This module states the properties
of these numbers, which are the conclusions of the three lemmas. They hold for every selected datum
or prefix input, so they precede the multipliers, the sign, the interval and the size. The lemmas
give the existence, and every smaller threshold has the same property.
-/

open Set
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Angular (Sphere)
open Initial.Annulus (CutoffInput Parameters)
open Optical.Lapse (NormalData ReferenceBounds ReferenceConstants)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis)
open Strategy.NormalGraph (prefixConstant)
open Strategy.Provisional
open Strategy.Selected (Datum Numbers)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### Qualitative charts -/

/-- The property of `a_q` in `st:fd152-4:prefix-inputs` for the preparation P. Every selected datum
with `η ≤ a`, exterior data on its fields and the `C¹` path of `1 - n` in the sum norm has the
prefix inputs with the unchanged sizes and a qualitative record with all conclusions of the lemma.
-/
def QualitativeGuarantee (P : Choices p) (a : ℝ) : Prop :=
  ∀ {q : Numbers} (Y : Datum.{u} P q) (hη : q.η ≤ 1), q.η ≤ a → ∀ {Λ : ℝ}
    (E : ExteriorData P.toPreparation Y.input Y.threshold Λ Y.geometry.transported)
    (hw : Y.LapsePath) (round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ),
      ∃ (K : ℝ) (R : (Y.inputs hη E hw).Qualitative (Λ := prefixConstant q.d) Y.compared),
        R.round = round ∧ PrefixConclusions R K

/-- The threshold `a_q` exists, by `st:fd152-4:prefix-inputs`. -/
theorem exists_qualitative (P : Choices p) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ QualitativeGuarantee.{u} P a :=
  Strategy.Selected.prefix_inputs P

theorem QualitativeGuarantee.mono {P : Choices p} {a b : ℝ} (h : QualitativeGuarantee.{u} P a)
    (hb : b ≤ a) : QualitativeGuarantee.{u} P b :=
  fun Y hη hq _ E hw round => h Y hη (hq.trans hb) E hw round

/-! ### Face records -/

/-- The property of `a_f` and of the constants k in `st:fd152-4:face-inputs` for the preparation P,
the constant `C_A'` of the angular cap bounds and `C_br`, at the distortion bound one. All prefix
inputs with the normal record at one, a qualitative record R on it, `η ≤ a` and broad rows at most
`C_br η` have the face records on the labels R, the conclusions of the angular chart lemma at
`h = C_br η` and `r = max(C_br,C_cap) η` with `C_cap = max(1,C_A')`, and the comparison by two of
both charts and of their sections. -/
structure FaceGuarantee (P : Choices p) (CA Cbr a : ℝ) (k : RecordConstants) : Prop where
  chart_le : k.chart ≤ k.face
  distortion : k.distortion = 1
  broad : k.broad = Cbr
  cap : k.cap = max 1 CA
  label : k.label = 128 * max Cbr (max 1 CA)
  profiles : k.profiles = P.seed.heat
  records : ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) {S d : ℝ} {z : Sizes}
    (I : Inputs P D hs S d z) (N : Strategy.Provisional.NormalRecord I k.distortion)
    (R : I.Qualitative N.comparison), z.η ≤ a → BroadRows I (Cbr * z.η) →
      ∃ F : FaceRecords k I, F.labels = R ∧
        128 * (max Cbr (max 1 CA) * z.η) ≤ 1/800 ∧
        AngularEstimates (I.uniformDatum N.comparison) I.plusSeed (max Cbr (max 1 CA) * z.η) ∧
        ChartEstimates I N.comparison R.toPrefixLabels k.chart (max Cbr (max 1 CA) * z.η) ∧
        (∃ H : R.toPrefixLabels.Comparison k.chart, LapseEstimates I N H k.lapse ∧
          OrdinaryEstimates I N.comparison H chart_le (Cbr * z.η) k.ordinary) ∧
        ∀ (σ : Sign) (θ : Sphere), (R.graphChart σ θ).Comparison 2 ∧
          (R.angularChart σ θ).Comparison 2 ∧
          ∀ t ∈ Icc 0 S, ∀ (c : ℝ) (y e : EuclideanSpace ℝ (Fin 2)),
            ((2:ℝ)⁻¹ * ‖e‖^2 ≤ (R.graphChart σ θ).metric (t,(c,y)) (0,e) (0,e) ∧
              (R.graphChart σ θ).metric (t,(c,y)) (0,e) (0,e) ≤ 2 * ‖e‖^2) ∧
            ((2:ℝ)⁻¹ * ‖e‖^2 ≤ (R.angularChart σ θ).metric (t,(c,y)) (0,e) (0,e) ∧
              (R.angularChart σ θ).metric (t,(c,y)) (0,e) (0,e) ≤ 2 * ‖e‖^2)

/-- The threshold `a_f` and the constants exist for all cap witnesses and every `C_br ≥ 1`, by
`st:fd152-4:face-inputs`. -/
theorem exists_face (P : Choices p) {εA CA Cbr : ℝ} (hA : AngularWitness P.toPreparation εA CA)
    (hbr : 1 ≤ Cbr) : ∃ (a : ℝ) (k : RecordConstants), 0 < a ∧ FaceGuarantee P CA Cbr a k := by
  obtain ⟨a,k,hK,ha,h₁,h₂,h₃,h₄,h₅,H⟩ :=
    face_inputs P P.seed.heat hA zero_le_one (le_refl (1:ℝ)) hbr
  exact ⟨a,k,ha,hK,h₁,h₂,h₃,h₄,h₅,H⟩

theorem FaceGuarantee.mono {P : Choices p} {CA Cbr a b : ℝ} {k : RecordConstants}
    (h : FaceGuarantee P CA Cbr a k) (hb : b ≤ a) : FaceGuarantee P CA Cbr b k :=
  { h with records := fun D hs _ _ _ I N R hz => h.records D hs I N R (hz.trans hb) }

/-! ### The exterior of a selected datum -/

/-- The property of `d_ext`, `m_ext` in `st:fd152-4:reference-exterior` for the witnesses k of
`st:a20-reference-unit:exterior`. Every selected datum with `d_* ≤ d_ext` and `m ≤ m_ext` has the
exterior data with `Λ = 2e^{2d_*}`, the path of `1 - n` in the sum norm and in the gradient norm,
both outputs of the reference lemma at k, and all items of the normal graph lemma. -/
def ExteriorGuarantee (k : ReferenceConstants A) (dext mext : ℝ) : Prop :=
  ∀ {p : Parameters A} {P : Choices p} {q : Numbers} (Y : Datum.{u} P q), q.d ≤ dext → q.m ≤ mext →
    Nonempty (ExteriorData P.toPreparation Y.input Y.threshold (prefixConstant q.d)
      Y.geometry.transported) ∧
    Y.LapsePath ∧ HomogeneousPath Y.framed ∧ ReferenceBounds k Y.normalData ∧
    (type_of% Y.normal_graph) ∧ (type_of% Y.derivatives) ∧ (type_of% Y.gradient_three) ∧
    (type_of% Y.curvature_path) ∧ (type_of% Y.lapse_gradient)

/-- The numbers `d_ext, m_ext ∈ (0,1]` exist for all witnesses with the conclusion of
`st:a20-reference-unit:exterior`, by `st:fd152-4:reference-exterior`. -/
theorem exists_exterior (k : ReferenceConstants A)
    (hk : ∀ {Z : Extension.Classical.ReferenceData A} {τ ε s m : ℝ} {D : NormalData s m},
      Optical.Lapse.ReferenceSlab Z τ ε D → ∀ d ∈ Icc 0 k.d₀,
        D.distortion ≤ ENNReal.ofReal d → m ≤ k.m₀ → ReferenceBounds k D) :
    ∃ dext ∈ Ioc (0:ℝ) 1, ∃ mext ∈ Ioc (0:ℝ) 1, ExteriorGuarantee.{u} k dext mext :=
  Strategy.Selected.reference_exterior k hk

theorem ExteriorGuarantee.mono {k : ReferenceConstants A} {d m d' m' : ℝ}
    (h : ExteriorGuarantee.{u} k d m) (hd : d' ≤ d) (hm : m' ≤ m) :
    ExteriorGuarantee.{u} k d' m' :=
  fun Y h₁ h₂ => h Y (h₁.trans hd) (h₂.trans hm)

end Curvature.NormalRecord
