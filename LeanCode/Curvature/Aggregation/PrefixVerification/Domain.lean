import Curvature.Aggregation.PrefixVerification.Isometry
import Curvature.LowReference.PreparedPrefix.Input
import Curvature.Strategy.PrefixWaves.Statement
import Curvature.Strategy.Provisional.Tails.Record

/-!
# Small selected prefixes lie in the conditional optical domain

For `st:zp-s147:prepared-prefix`. In the definition of `D₀` the first two terminal rows, the common
isometry, the provisional inputs, the normal record at distortion bound one and the charts are
imposed on the datum. On a selected prefix of sufficiently small size all of them are conclusions.
The rows and the isometry are those of `st:a28-optical-prefix:main` on the whole interval, the
inputs and the normal record are those of the normal record of the prefix, and the charts are those
of `st:a28-optical-prefix:tails` in the projection bases of the prefix and in any round bases. The
size threshold is chosen after the parameters of `D₀` and the optical constants, and before the
multipliers, the product and the bases.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixVerification

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open LowReference.PreparedPrefix (lapse_path)
open NormalRecord (Multipliers)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis)
open PrefixData (Base BaseChoices Domain DomainChoices)
open Strategy.NormalGraph (prefixConstant)
open Strategy.PrefixWaves (AlignedPhases OpticalConstants)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

section Records
variable {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)

/-- The product of a selected prefix carries provisional inputs, since the exterior bounds and the
`C¹` path of `1-n` belong to its normal record. -/
theorem isProvisional : X.IsProvisional :=
  X.isProvisional_iff.mpr ⟨LowReference.PreparedPrefix.inputs X.record,rfl⟩

/-- The normal record of the inputs at every distortion bound `d₀ ≥ d_*`. -/
theorem normalRecord {d₀ : ℝ} (hd : μ.d ≤ d₀) : NormalRecord (isProvisional X).inputs d₀ :=
  X.record.datum.normalRecord (hη := X.record.unit) (E := X.record.exteriorData)
    (hw := lapse_path X.record) hd

/-- The exterior data of the normal record for the comparison at distortion bound one. -/
def exteriorOne : ExteriorData C.low.choices.toPreparation X.record.datum.input
    X.record.datum.threshold (prefixConstant 1) X.record.datum.geometry.transported :=
  have N := normalRecord X μ.range.2
  { X.record.exteriorData with
    one_le := N.comparison.one_le
    comparison := fun t ht x v => N.comparison (t,x) ⟨ht,mem_univ x⟩ v }

end Records

/-- Below a size which depends on the preparation only, every selected prefix has transported charts
in its projection bases and in given round bases, as labels for its normal record at distortion
bound one. -/
theorem exists_labels (C : BaseChoices p) : ∃ a ∈ Ioc (0:ℝ) 1, ∀ {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C μ ε), X.record.q.η ≤ a → ∀ round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ,
      ∃ L : (isProvisional X).inputs.Qualitative (normalRecord X μ.range.2).comparison,
        L.plane = X.plane ∧ L.round = round := by
  obtain ⟨a,ha,H⟩ := tails C.low.choices.toPreparation one_pos
  refine ⟨a,ha,fun {μ ε} X hX round => ?_⟩
  obtain ⟨K,hK,-,hL⟩ := H X.record.datum.input X.record.datum.threshold
    (X.record.datum.size_le_η.trans hX) (exteriorOne X) X.orientation
  obtain ⟨L,h₁,h₂,hc⟩ := hL X.plane round
  exact ⟨hc.record hK fun σ θ => X.positive (L.graphChart σ θ) fun x =>
    ((hc.caps σ θ x).1).trans (by rw [h₁]),h₁,h₂⟩

/-- **The conditional optical domain on small prefixes.** Let the constants w satisfy
`st:a28-optical-prefix:main` for the preparation of the parameters, let `C_br` be at least the broad
constant of w, and let the tests of the parameters give `d_* ≤ min(d₀,d_opt)` and `M²ε ≤ η_opt`.
Then below one size in `(0,1/64]`, which precedes the multipliers and the product, every selected
prefix is a datum of `D₀`, with charts in any given round bases. -/
theorem exists_domain (C : DomainChoices p) {w : OpticalConstants} {K₀ : ℝ}
    (hw : w.Guarantee.{u} C.low.choices K₀) (hbr : w.bootstrap.broad ≤ C.Cbr)
    (hd : C.tolerance ≤ min C.low.exterior.d₀ w.record.distortion) (he : C.energy ≤ w.threshold) :
    ∃ η₀ ∈ Ioc (0:ℝ) (1/64), η₀ ≤ w.threshold ∧ ∀ {μ : Multipliers C.low} {ε : ℝ}
      (X : Base.{u} C.toBaseChoices μ ε), X.record.q.η ≤ η₀ →
        ∀ round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ,
          ∃ D : Domain C X, D.labels.round = round := by
  obtain ⟨a,ha,HL⟩ := exists_labels.{u} C.toBaseChoices
  refine ⟨min (1/64) (min w.threshold a),⟨lt_min (by norm_num) (lt_min w.threshold_mem.1 ha.1),
    min_le_left _ _⟩,(min_le_right _ _).trans (min_le_left _ _),fun {μ ε} X hX round => ?_⟩
  have h₁ : X.record.q.η ≤ w.threshold := hX.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₂ : X.record.q.η ≤ a := hX.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h₃ : μ.d ≤ w.record.distortion := X.distortion.trans (hd.trans (min_le_right _ _))
  obtain ⟨L,hL,hr⟩ := HL X h₂ round
  -- the optical conclusions for the provisional inputs on the whole interval
  have O := (hw.selected X.record.datum h₃ (max_le h₁ (X.energy.trans he))).outputs
    (isProvisional X).inputs rfl
  have hS : X.S ∈ Ioc 0 X.S := ⟨X.T.pos,le_rfl⟩
  obtain ⟨hc,K,R,-,hP⟩ := O.labels round
  obtain ⟨N,R',-⟩ := hP.prefixes w.record.distortion ⟨h₃,w.distortion_mem.2⟩ X.S hS
  have H : AlignedPhases (isProvisional X).inputs := (O.prefixes X.S hS N R').aligned
  have hrow (i : Fin 3) : (isProvisional X).inputs.runningRow i X.S ≤
      ENNReal.ofReal (C.Cbr * X.record.q.η) :=
    (O.rows.bound i X.S ⟨X.T.pos.le,le_rfl⟩).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hbr (X.record.q.sizes X.record.unit).η_mem.1.le))
  exact ⟨{
    exterior := X.distortion.trans (hd.trans (min_le_left _ _))
    provisional := isProvisional X
    normal := normalRecord X μ.range.2
    labels := L
    plane := hL
    first := hrow 0
    second := hrow 1
    isometry := commonIsometry hc H },hr⟩

end Curvature.Aggregation.PrefixVerification
