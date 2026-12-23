import Curvature.Aggregation.PrefixData.Angular.Main
import Curvature.Aggregation.PrefixDomain.Main
import Curvature.Aggregation.PrefixHeat.Exterior
import Curvature.Aggregation.PrefixVerification.Conditional
import Curvature.Aggregation.PrefixVerification.Tests

/-!
# Verification of the selected prefix preparation

Theorem `st:zp-s147:prepared-prefix`. For full parameters `G` with fitted angular witnesses, whose
low bounds have the witnesses `w` of the optical theorem with `C_br`, the choices `E` of the
prepared fields follow the parameters and the cutoff bound `B_q`. Then come `η₀ ∈ (0,1/64]` and one
bound `B ≥ 1`. For all multipliers and all data of size at most `η₀` the datum lies in `D₀` and has
a preparation of `st:zp-s147:prefix-fields` with the bound `B` on both increasing branches. The
parameters exist at every `r_* ≥ 1`, at the diameter bound `1/4` and at every separation factor.
-/

open Set
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixVerification

open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical.Lapse (prefixRatio)
open Optical.Lapse.FixedExterior (ExteriorCutoff)
open PrefixAngular (Fitted)
open PrefixData (BaseChoices Domain FullChoices Input)
open PrefixDomain (prefix_domain)
open Strategy.PrefixWaves (OpticalConstants)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Theorem** `st:zp-s147:prepared-prefix` at prescribed parameters. The low bounds, comparisons,
profiles, angular witnesses, caps and cap systems are those of `G`. The optical witnesses `w` belong
to its low bounds, `C_br` is at least their bound, and the thresholds of the distortion and of
`M²ϵ` are at most those of the optical theorem. The numbers `E`, `η₀` and `B` precede the
multipliers `C₀ ≥ max(16,C_prep)`, `M ≥ 1` and the datum. -/
theorem prepared_prefix (G : FullChoices.{u} p) (hG : Fitted.{u} G.toIndividualChoices)
    {w : OpticalConstants} {K₀ Bq : ℝ} (hw : w.Guarantee.{u} G.low.choices K₀)
    (hbr : w.bootstrap.broad ≤ G.Cbr)
    (hd : G.tolerance ≤ min G.low.exterior.d₀ w.record.distortion) (he : G.energy ≤ w.threshold)
    (hq : 1 ≤ Bq)
    (hcut : ExteriorCutoff (normalEnd G.R₀) Bq G.R₁ fun x => ((1 - G.χ₀ x : ℝ) : ℂ)) :
    ∃ E : FieldChoices G.choices, (E.optical.Bq = Bq ∧ E.optical.assembly = G.assembly ∧
        ∃ h : 0 < min G.tests.c G.cF, E.optical.tests = G.restricted.withAperture h) ∧
      ∃ η₀ ∈ Ioc (0:ℝ) (1/64), ∃ B : ℝ, 1 ≤ B ∧ ∀ {μ : Multipliers G.low} {ε : ℝ}
        (X : Input.{u} G.choices μ ε), X.record.q.η ≤ η₀ →
          Nonempty (Domain G.toDomainChoices X) ∧ Nonempty (PrefixFields E X B) := by
  obtain ⟨E,h₁,h₂,h₃,-,H⟩ := prefix_domain G hG hq hcut
  obtain ⟨η₀,hη,B,hB,-,h⟩ := prepared_prefix_from G hw hbr hd he H
  exact ⟨E,⟨h₁,h₂,h₃⟩,η₀,hη,B,hB,h⟩

/-- **Theorem** `st:zp-s147:prepared-prefix` with its choice of the parameters. The common exterior
and framed choices `C` with the optical witnesses `w` at the low bounds, the exponent `β`, the
number `r_* ≥ 1` and the separation factor `c₀ ∈ (0,1]` are arbitrary. There are parameters over `C`
with these numbers, the diameter bound `1/4` and all numerical tests of the theorem on `K`, `A`,
`d₀` and `c_*`. For them the prepared choices, `η₀` and the bound exist before the multipliers. -/
theorem exists_prepared_prefix (C : BaseChoices p) (hC : C.Λ = prefixRatio) {β r c₀ K₀ : ℝ}
    (hβ : β ∈ Ioo (0:ℝ) (1/2)) (hr : 1 ≤ r) (hc : c₀ ∈ Ioc (0:ℝ) 1) {w : OpticalConstants}
    (hw : w.Guarantee.{u} C.low.choices K₀)
    (hd : C.tolerance ≤ min C.low.exterior.d₀ w.record.distortion) (he : C.energy ≤ w.threshold) :
    ∃ G : FullChoices.{u} p, (G.toBaseChoices = C ∧ G.exponent = β ∧
        G.Cbr = w.bootstrap.broad ∧ Fitted.{u} G.toIndividualChoices) ∧
      (G.r = r ∧ G.tests.dIn = 1/4 ∧ G.cap.caps.r = r ∧ G.cap.caps.c₀ = c₀) ∧
      (1 ≤ G.comparisons.K ∧ G.comparisons.K ≤ G.comparisons.A ∧
        (0 < G.cap.caps.d₀ ∧ G.cap.caps.d₀ ≤ 1/4 ∧ G.comparisons.K * G.cap.caps.d₀ < 1) ∧
        (0 < G.cap.caps.c ∧ G.cap.caps.c ≤ min (1/8) (128 * G.comparisons.K^2)⁻¹) ∧
        6 * (2 * max 1 (max G.comparisons.A G.comparisons.K)) * G.cap.caps.c / r ≤
          (100 * G.comparisons.K^3)⁻¹ ∧
        G.comparisons.K * (G.cap.caps.d₀ + 4 * G.cap.caps.c) ≤ 1) ∧
      ∃ E : FieldChoices G.choices, ∃ η₀ ∈ Ioc (0:ℝ) (1/64), ∃ B : ℝ, 1 ≤ B ∧
        ∀ {μ : Multipliers G.low} {ε : ℝ} (X : Input.{u} G.choices μ ε), X.record.q.η ≤ η₀ →
          Nonempty (Domain G.toDomainChoices X) ∧ Nonempty (PrefixFields E X B) := by
  obtain ⟨D,rfl,rfl,h₀⟩ := PrefixData.exists_domainChoices C hC hβ w.bootstrap.one_broad
  obtain ⟨G,rfl,hG,rfl,h₂,-,h₃⟩ := PrefixData.exists_parameters.{u} D (d := 1/4) (b := 1)
    hr (by norm_num) one_pos hc
  obtain ⟨⟨Bq,hq,hcut⟩,-⟩ := PrefixData.exists_exterior.{u} G.toDomainChoices
  obtain ⟨E,-,h⟩ := prepared_prefix G hG hw h₀.ge hd he hq hcut
  obtain ⟨⟨-,t₁⟩,⟨-,-,t₂,t₃⟩,⟨t₄,t₅,-,t₆⟩,⟨t₇,-⟩,⟨t₈,t₉,t,-⟩,-⟩ := parameter_tests G
  exact ⟨G,⟨rfl,rfl,h₀,hG⟩,⟨rfl,h₂,t₁,h₃⟩,
    ⟨t₂,t₃,⟨t₄,t₅.trans_eq h₂,t₆⟩,⟨t₇,t₈⟩,t₉,t⟩,E,h⟩

end Curvature.Aggregation.PrefixVerification
