import Curvature.Aggregation.PrefixData.Angular.Main
import Curvature.Aggregation.PrefixVerification.Products
import Curvature.Preparation.Angular.Full
import Curvature.Preparation.Parameters

/-!
# Cap choices for both signed domains

Lemma `st:ff208-1:angular`. Let I and the parameters `P(1)` with `Λ_g = 2e²` be given. At `r_* = 1`
and `d_in = 1/4` the assembly parameters and one set of angular witnesses for `{-4,…,3}` are chosen
for `P(1)`. Then come the numbers `H,K_sh` of the individual estimates, `K = max(H,Λ_g)`, the
prefactors `C_a` and `4max(1,√K C_a)` at the transport base `A₀ = K`, and `A ≥ K` above the bases of
the half-sectors. The diameter `d₀ = 1/(4K)` and the aperture `c_* = ½min{c_a,1/(1200AK³)}` are
chosen last, with the cap systems of the fixed family of partitions at `c₀ = 1`. This is `P(2)`.
The same caps, the same K and A and the exterior witnesses at `B_q` are admissible for the signed
domain of `st:p1-pullback:domain` and for the physical input of `st:fm147-2:physical-data`, at all
values of their other constants.
-/

open Set
noncomputable section

universe u

namespace Curvature.Preparation

open Aggregation (CapConstants FieldChoices normalEnd)
open Aggregation.PrefixAngular (exists_fitted)
open Aggregation.PrefixData (BaseChoices prefix_comparisons)
open Optical.Lapse (prefixRatio)
open Optical.Lapse.FixedExterior (ExteriorCutoff)

variable {I : InitialParameters}

namespace AngularParameters

variable {P : LowParameters.{u} I} (Q : AngularParameters P)

/-- The common comparison number `K` of `P(2)`. -/
def K : ℝ := Q.full.comparisons.K

/-- The common bound `A ≥ K` of the bases of `P(2)`. -/
def A : ℝ := Q.full.comparisons.A

/-- The constants `c_*,c₀,r_*,d₀` and the macrocap count of `P(2)`. -/
def caps : CapConstants := Q.full.cap.caps

/-- The tolerances of `P(2)` are those of `P(1)`: `d_low` bounds the distortion, and `η_low` bounds
`C₀Mε` and separately `M²ε`. -/
theorem thresholds : Q.full.tolerance = P.common.input.dlow ∧
    Q.full.optical = P.common.input.ηlow ∧ Q.full.energy = P.common.input.ηlow := by
  have h := Q.same.1.1
  exact ⟨(congrArg BaseChoices.tolerance h).trans P.thresholds_eq.1,
    (congrArg BaseChoices.optical h).trans P.thresholds_eq.2.1,
    (congrArg BaseChoices.energy h).trans P.thresholds_eq.2.2⟩

/-- The exterior cutoff `1 - χ₀` of `P(2)` has the bound `B_q` of `P(1)`. -/
theorem outer : ExteriorCutoff (normalEnd Q.full.R₀) P.Bq Q.full.R₁
    fun x => ((1 - Q.full.χ₀ x : ℝ) : ℂ) := by
  have h : ∀ b, b = P.base →
      ExteriorCutoff (normalEnd b.R₀) P.Bq b.R₁ fun x => ((1 - b.χ₀ x : ℝ) : ℂ) := by
    rintro _ rfl
    exact P.outer
  exact h _ Q.same.1.1

/-- The parameters `P(2)` serve the signed domain of `st:p1-pullback:domain` and the physical input
of `st:fm147-2:physical-data`. For every `K_e ≥ 1`, all sizes `η_cap,η_broad > 0`, every length
`ℓ > 0` of the label interval, every `N ≥ K` for the estimate constants and every affine radius
there are choices of both. Both have the caps of `P(2)`, with `c_* ≤ min(c_{*,0},c_F)` and
`d₀ ≤ d_in`, and the exterior witnesses `η_ext,C_E` at the bound `B_q` of `P(1)`. The chord
constant is `K` and the base is `A`. The angular tests are the witnesses for `{-3,…,3}`. -/
theorem exists_fields {Ke ηc ηb ℓ N Raff : ℝ} (he : 1 ≤ Ke) (hηc : 0 < ηc) (hηb : 0 < ηb)
    (hℓ : 0 < ℓ) (hN : Q.K ≤ N) (hR : 1 ≤ Raff) : ∃ E : FieldChoices Q.full.choices,
      (E.prepared.caps = Q.caps ∧ E.physical.caps = Q.caps) ∧
      (E.prepared.Kch = Q.K ∧ E.prepared.base = Q.A ∧ E.prepared.Kf ≤ Q.K) ∧
      (E.prepared.Bq = P.Bq ∧ E.physical.Bq = P.Bq) ∧
      (E.prepared.Ke = Ke ∧ E.physical.Ke = Ke ∧ E.physical.ηe = E.prepared.ηext ∧
        E.physical.Ce = E.prepared.CE) ∧
      (E.prepared.assembly = Q.full.assembly ∧ E.prepared.ηcap = ηc ∧ E.prepared.ηbroad = ηb ∧
        ∃ h : 0 < min Q.full.tests.c Q.full.cF,
          E.prepared.tests = Q.full.restricted.withAperture h) ∧
      E.prepared.products = Q.full.productConstants ℓ hN hR := by
  obtain ⟨E,e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ :=
    FieldChoices.exists_products Q.full he P.one_le_Bq Q.outer hηc hηb hℓ hN hR
  obtain ⟨-,-,h₁,h₂,h₃,h₄,-⟩ := E.common
  exact ⟨E,⟨h₁,h₁⟩,⟨h₂,h₃,h₄⟩,⟨e₃,e₃⟩,⟨e₂,e₂,rfl,rfl⟩,⟨e₁,e₄,e₅,e₆⟩,e₇⟩

end AngularParameters

/-- **Lemma** `st:ff208-1:angular`. For the parameters `P(1)` over I with `Λ_g = 2e²` and every
shear bound `b > 0` of the aperture there are parameters `P(2)` over `P(1)` with common bounds
`1 ≤ K ≤ A`, the diameter `d₀ = 1/(4K)`, the aperture `0 < c_* ≤ 1/8` and cap systems with
`r_* = c₀ = 1` at all frequencies, which are formed from the fixed family of partitions. The upper
diameter of the angular witnesses is `1/4`. The aperture is `½min{c_a,1/(1200AK³)}` with
`c_a = min{c_{*,0},c_F,b}`. The number K is at least `H` and `Λ_g`, the transport base is `K`, and
its prefactor is `4max(1,√K C_a)`. By `AngularParameters.exists_fields` the same parameters serve
the signed domain and the physical input. -/
theorem exists_angularParameters (P : LowParameters.{u} I) (h : P.base.Λ = prefixRatio) {b : ℝ}
    (hb : 0 < b) : ∃ Q : AngularParameters P,
      ((1 ≤ Q.K ∧ Q.K ≤ Q.A) ∧ Q.caps.d₀ = 1 / (4 * Q.K) ∧ (0 < Q.caps.c ∧ Q.caps.c ≤ 1/8) ∧
        Q.caps.r = 1 ∧ Q.caps.c₀ = 1) ∧ IsFamily Q.full.cap.system ∧
      (Q.full.r = 1 ∧ Q.full.tests.dIn = 1/4 ∧ Q.full.cShear = b ∧
        Q.caps.c = min (min (min Q.full.tests.c Q.full.cF) b) (1 / (1200 * Q.A * Q.K^3)) / 2) ∧
      max Q.full.comparisons.H P.base.Λ ≤ Q.K ∧ Q.full.comparisons.A₀ = Q.K ∧
        Q.full.comparisons.prefactor = 4 * max 1 Q.full.comparisons.Cfull := by
  obtain ⟨D,hD₀,hD,hr,hd,hs⟩ := exists_fitted.{u} (P.domain h) (r := 1) (d := 1/4) (b := b) le_rfl
    (by norm_num) hb
  obtain ⟨H,Ksh,-,hc⟩ := prefix_comparisons hD
  obtain ⟨F,e₁,-,e₂,e₃,e₄,e₅,-⟩ := hc (K := max H P.base.Λ) (A₀ := max H P.base.Λ)
    (a := max (max H P.base.Λ) D.tests.half) (le_max_left _ _) le_rfl le_rfl le_rfl
    (le_max_left _ _) le_rfl (le_max_right _ _)
  obtain ⟨f₁,f₂,⟨f₃,f₄,f₅,f₆⟩,f₇⟩ := familyChoices_spec F hr hd
  have hK : 1 ≤ F.K := F.spec.1.2.2.2.2.1
  refine ⟨⟨h,familyChoices F hr hd,hD₀,hD⟩,⟨⟨hK,F.K_le_A₀.trans F.A₀_le_A⟩,f₆,
    ⟨(familyChoices F hr hd).cap.caps.c_mem.1,(familyChoices F hr hd).cap.caps.c_mem.2⟩,f₅,f₄⟩,f₇,
    ⟨hr,hd,hs,?_⟩,(e₁.symm ▸ e₂.symm ▸ le_rfl : max F.H P.base.Λ ≤ F.K),e₄.trans e₂.symm,?_⟩
  · refine f₃.trans ?_
    rw [familyAperture,ceiling_eq,hs]
    rfl
  · change F.prefactor = 4 * max 1 (√F.K * F.Ca)
    rw [e₅,e₂,e₃]

end Curvature.Preparation
