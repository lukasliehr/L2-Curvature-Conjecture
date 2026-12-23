import Curvature.Aggregation.PrefixData.Parameters
import Curvature.Aggregation.PrefixVerification.Domain
import Curvature.Aggregation.PreparedPrefix.Completion

/-!
# The preparation of a selected prefix from its signed domains

The part of `st:zp-s147:prepared-prefix` after Lemma `st:fd147-3:domain`. The hypothesis is the
conclusion of that lemma at given parameters E of the prepared fields: on all sufficiently small
data of `D₀` both increasing branches have prepared signed prefixes. Since every small selected
prefix lies in `D₀`, there are one size `η₀ ∈ (0,1/64]` and one bound `B ≥ 1`, which precede the
multipliers and the product, with a preparation of both fields on every prefix of size at most `η₀`.
The theorem of this file is conditional on the domain lemma.
-/

open Set
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixVerification

open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical.NormalData (Sign)
open PrefixData (Base Domain FullChoices Input)
open Strategy.PrefixWaves (OpticalConstants)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Both increasing branches of an input at the full parameters have prepared signed prefixes for
the parameters `E`. This is the conclusion of Lemma `st:fd147-3:domain` on one datum. -/
def SignedDomains {G : FullChoices.{u} p} (E : FieldChoices G.choices) {μ : Multipliers G.low}
    {ε : ℝ} (X : Input.{u} G.choices μ ε) : Prop :=
  ∀ σ : Sign, ∃ Z : SignedPrefix G.choices.signed X.S X.record.q.η,
    X.Selects σ Z ∧ IsPrepared E.prepared Z

/-- **The preparation from the signed domains.** Let the optical constants w and the tests of the
parameters be as in `exists_domain`, and let the signed domains of `st:fd147-3:domain` hold for `E`
on all sufficiently small data of `D₀`. Then below one size every selected prefix is a datum of `D₀`
and has a preparation of `st:zp-s147:prefix-fields` with one bound B. The size and the bound precede
the multipliers, `ε` and the product. -/
theorem prepared_prefix_from (G : FullChoices.{u} p) {w : OpticalConstants} {K₀ : ℝ}
    (hw : w.Guarantee.{u} G.low.choices K₀) (hbr : w.bootstrap.broad ≤ G.Cbr)
    (hd : G.tolerance ≤ min G.low.exterior.d₀ w.record.distortion) (he : G.energy ≤ w.threshold)
    {E : FieldChoices G.choices}
    (H : G.toDomainChoices.Small.{u} fun X _ => SignedDomains E X) :
    ∃ η₀ ∈ Ioc (0:ℝ) (1/64), ∃ B : ℝ, 1 ≤ B ∧ E.IsBound B ∧ ∀ {μ : Multipliers G.low} {ε : ℝ}
      (X : Input.{u} G.choices μ ε), X.record.q.η ≤ η₀ →
        Nonempty (Domain G.toDomainChoices X) ∧ Nonempty (PrefixFields E X B) := by
  obtain ⟨a,ha,-,HD⟩ := exists_domain.{u} G.toDomainChoices hw hbr hd he
  obtain ⟨b,hb,H⟩ := H
  have key {μ : Multipliers G.low} {ε : ℝ} (X : Input.{u} G.choices μ ε)
      (hX : X.record.q.η ≤ min a b) : ∃ _ : Domain G.toDomainChoices X, SignedDomains E X := by
    obtain ⟨D,-⟩ := HD X (hX.trans (min_le_left _ _)) fun _ θ => Optical.PhaseSlab.planeBasis θ
    exact ⟨D,H X D (hX.trans (min_le_right _ _))⟩
  obtain ⟨B,h₁,hB,HB⟩ := PrefixFields.exists_of_domain (E := E) (η₀ := min a b)
    fun X hX => (key X hX).choose_spec
  exact ⟨min a b,⟨lt_min ha.1 hb.1,(min_le_left _ _).trans ha.2⟩,B,h₁,hB,
    fun X hX => ⟨⟨(key X hX).choose⟩,HB X hX⟩⟩

end Curvature.Aggregation.PrefixVerification
