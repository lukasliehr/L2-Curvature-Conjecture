import Curvature.Aggregation.PreparedPrefix.Parameters

/-!
# The constants of the products over the full parameters

For `st:zp-s147:prepared-prefix`. After the parameters of `st:fd147-3:parameters` the constants of
the ordered products are chosen with the chord constant `K_ch = K`, the base A, the threshold `r_*`
and the transport numbers `K,K_sh,A₀` with their prefactor. The section bound is `K_f = K`. One
number `N ≥ K` serves as `K₁`, `K_b`, `C_sec` and as the constant of the individual and the ordered
caps. The affine radius and the length of the label interval are free. With these constants the
choices of both prepared fields exist over the parameters, for every `K_e ≥ 1`, every bound
`B_q ≥ 1` of the exterior cutoff and all sizes `η_cap,η_broad > 0`.
-/

open Set
noncomputable section

universe u

namespace Curvature.Aggregation

open Initial.Annulus (Parameters)
open Optical.Lapse.FixedExterior (ExteriorCutoff)
open PrefixData (FullChoices)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The constants of the ordered products over the full parameters. The number `N ≥ K` bounds `K₁`,
`K_b`, `C_sec` and the constants of the caps, `ℓ` bounds the label interval, and the affine radius
is at least one. The other constants are the numbers `K,K_sh,A₀`, the prefactor, `A` and `r_*` of
the parameters. -/
def PrefixData.FullChoices.productConstants (G : FullChoices.{u} p) (ℓ : ℝ) {N Raff : ℝ}
    (hN : G.comparisons.K ≤ N) (hR : 1 ≤ Raff) : ProductConstants :=
  have hK : 1 ≤ G.comparisons.K := G.comparisons.spec.1.2.2.2.2.1
  have hA : G.comparisons.K ≤ G.comparisons.A := G.comparisons.K_le_A₀.trans G.comparisons.A₀_le_A
  { single :=
      { K := G.comparisons.K
        A := G.comparisons.A
        C := N
        one_le_K := hK
        K_le_A := hA
        one_le_C := hK.trans hN }
    ℓ := ℓ
    K := G.comparisons.K
    A := G.comparisons.A
    C := N
    single_le := le_rfl
    K_le_A := hA
    one_le_C := hK.trans hN
    r₀ := G.r
    one_le_r₀ := G.one_le_r
    K₁ := N
    one_le_K₁ := hK.trans hN
    Kb := N
    one_le_Kb := hK.trans hN
    Kf := G.comparisons.K
    Raff := Raff
    Ktr := G.comparisons.K
    Ksh := G.comparisons.Ksh
    A₀ := G.comparisons.A₀
    C₀ := G.comparisons.prefactor
    Csec := N
    one_le_Kf := hK
    one_le_Raff := hR
    one_le_Ktr := hK
    one_le_Ksh := G.comparisons.one_le_Ksh
    one_le_A₀ := hK.trans G.comparisons.K_le_A₀
    one_le_C₀ := (by linarith [le_max_left (1:ℝ) (√G.comparisons.K * G.comparisons.Ca)] :
      (1:ℝ) ≤ 4 * max 1 (√G.comparisons.K * G.comparisons.Ca)).trans G.comparisons.prefactor_ge
    one_le_Csec := hK.trans hN
    Kf_le := le_rfl
    Ktr_le := hA
    A₀_le := G.comparisons.A₀_le_A
    single_le_A := le_rfl }

/-- The numbers of the constants of the products. All of them hold by definition. -/
theorem PrefixData.FullChoices.productConstants_spec (G : FullChoices.{u} p) (ℓ : ℝ) {N Raff : ℝ}
    (hN : G.comparisons.K ≤ N) (hR : 1 ≤ Raff) : let m := G.productConstants ℓ hN hR
    (m.K = G.comparisons.K ∧ m.A = G.comparisons.A ∧ m.r₀ = G.r ∧ m.ℓ = ℓ ∧ m.Raff = Raff) ∧
      (m.Kf = G.comparisons.K ∧ m.Ktr = G.comparisons.K ∧ m.Ksh = G.comparisons.Ksh ∧
        m.A₀ = G.comparisons.A₀ ∧ m.C₀ = G.comparisons.prefactor) ∧
      (m.single.K = G.comparisons.K ∧ m.single.A = G.comparisons.A ∧ m.single.C = N) ∧
      m.C = N ∧ m.K₁ = N ∧ m.Kb = N ∧ m.Csec = N :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

/-- The choices of the prepared fields exist over all full parameters with the assembly, the
restricted angular tests and the constants of the products above. The numbers `K_e,B_q ≥ 1`, the
sizes `η_cap,η_broad > 0`, the length `ℓ > 0`, `N ≥ K` and the affine radius are arbitrary. -/
theorem FieldChoices.exists_products (G : FullChoices.{u} p) {Ke Bq ηc ηb ℓ N Raff : ℝ}
    (he : 1 ≤ Ke) (hq : 1 ≤ Bq)
    (hcut : ExteriorCutoff (normalEnd G.R₀) Bq G.R₁ fun x => ((1 - G.χ₀ x : ℝ) : ℂ))
    (hηc : 0 < ηc) (hηb : 0 < ηb) (hℓ : 0 < ℓ) (hN : G.comparisons.K ≤ N) (hR : 1 ≤ Raff) :
    ∃ E : FieldChoices G.choices, E.optical.assembly = G.assembly ∧ E.optical.Ke = Ke ∧
      E.optical.Bq = Bq ∧ E.optical.ηcap = ηc ∧ E.optical.ηbroad = ηb ∧
      (∃ h : 0 < min G.tests.c G.cF, E.optical.tests = G.restricted.withAperture h) ∧
        E.optical.products = G.productConstants ℓ hN hR :=
  FieldChoices.exists_full G he hq hcut hηc hηb _ rfl rfl rfl hℓ hN

end Curvature.Aggregation
