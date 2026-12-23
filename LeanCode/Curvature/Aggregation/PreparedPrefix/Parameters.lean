import Curvature.Aggregation.PrefixData.Parameters
import Curvature.Aggregation.PreparedPrefix.Choices

/-!
# The choices of the prepared fields over the full parameters

For Definition `st:zp-s147:prefix-fields` over the parameters of `st:fd147-3:parameters`. The caps
of the full parameters satisfy `d₀ ≤ d_in` and `c_* ≤ min(c_{*,0},c_F)` for the restricted angular
witnesses with the powers `-3,…,3`. Hence the choices of both fields exist over these parameters,
with their assembly, a prescribed bound `B_q` of the exterior cutoff and all constants of the
products at `K_ch = K`, the base `A` and the threshold `r_*`. The threshold of the witnesses for the
aperture becomes `min(c_{*,0},c_F)`. The angular estimates do not depend on this threshold.
-/

open Set
noncomputable section

universe u

namespace Curvature.Aggregation

open Initial.Annulus (Parameters)
open Optical.Lapse.FixedExterior (ExteriorCutoff)
open PrefixData (FullChoices)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The choices of the prepared fields exist over all full parameters. The assembly is that of the
parameters, and the angular tests are the restricted witnesses with the aperture threshold
`min(c_{*,0},c_F)`. The numbers `K_e,B_q ≥ 1`, the sizes `η_cap,η_broad > 0` and the constants of
the products are arbitrary. -/
theorem FieldChoices.exists_full (G : FullChoices.{u} p) {Ke Bq ηc ηb : ℝ} (he : 1 ≤ Ke)
    (hq : 1 ≤ Bq) (hcut : ExteriorCutoff (normalEnd G.R₀) Bq G.R₁ fun x => ((1 - G.χ₀ x : ℝ) : ℂ))
    (hηc : 0 < ηc) (hηb : 0 < ηb) (m : ProductConstants) (hK : m.K = G.comparisons.K)
    (hA : m.A = G.comparisons.A) (hr : m.r₀ = G.r) (hℓ : 0 < m.ℓ) (hf : m.Kf ≤ m.K₁) :
    ∃ E : FieldChoices G.choices, E.optical.assembly = G.assembly ∧ E.optical.Ke = Ke ∧
      E.optical.Bq = Bq ∧ E.optical.ηcap = ηc ∧ E.optical.ηbroad = ηb ∧
      (∃ h : 0 < min G.tests.c G.cF, E.optical.tests = G.restricted.withAperture h) ∧
        E.optical.products = m := by
  obtain ⟨⟨-,h₁,-⟩,-⟩ := G.cap.spec
  have h₂ : G.cap.caps.c ≤ G.cF := h₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨E,e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := FieldChoices.exists_choices G.choices G.assembly G.exterior_eq
    G.seed_eq he hq hcut hηc hηb G.restricted rfl G.cap.diameter (h₁.trans (min_le_left _ _)) h₂ m
    hK hA (hr.trans G.cap.r_eq.symm) hℓ hf
  exact ⟨E,e₁,e₂,e₃,e₄,e₅,⟨_,e₆⟩,e₇⟩

/-- The angular estimates hold for every threshold of the aperture which allows the caps, since the
records and the bounds do not depend on it. -/
theorem SectorDatum.Estimates.withAperture {C : OpticalChoices p} {S η h : ℝ}
    {X : SignedPrefix C.toPrefixChoices S η} {D : SectorDatum C X h} {T : AngularTests}
    (H : D.Estimates T) {a : ℝ} (ha : 0 < a) (hc : C.caps.c ≤ a) :
    D.Estimates (T.withAperture ha) :=
  ⟨⟨H.admits.1,hc⟩,H.chart,H.size,H.shear,H.heat,H.symbols,H.fixed,H.rays⟩

end Curvature.Aggregation
