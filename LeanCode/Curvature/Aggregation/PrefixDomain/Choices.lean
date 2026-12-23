import Curvature.Aggregation.PrefixVerification.Products

/-!
# The numbers of the signed preparation domain

Lemma `st:fd147-3:domain`, the numbers which precede the prefix. The comparison constant `K`, the
base `A`, the split constant `K_sh`, the base `A₀` and the prefactor of the radial inputs are those
of the full parameters `st:fd147-3:parameters`. The exterior constants `K_e,B_q`, the sizes of the
cap data and the length of the label interval are free. One number `a ≥ K` serves as the prefactor
of the individual caps and as the constant of the geometric, normal and sectional bounds. The
resulting choices of the prepared fields belong to the selected prefixes of the parameters.
-/

open Set
noncomputable section

universe u

namespace Curvature.Aggregation.PrefixDomain

open Initial.Annulus (Parameters)
open Optical.Lapse.FixedExterior (ExteriorCutoff)
open PrefixData (FullChoices)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The free numbers of the prepared fields over the full parameters `G`. The exterior witnesses
`η_ext,C_E` belong to `(K_e,R₀,R₁,B_q)`. -/
structure DomainNumbers (G : FullChoices.{u} p) where
  Ke : ℝ
  one_le_Ke : 1 ≤ Ke
  Bq : ℝ
  one_le_Bq : 1 ≤ Bq
  cutoff : ExteriorCutoff (normalEnd G.R₀) Bq G.R₁ fun x => ((1 - G.χ₀ x : ℝ) : ℂ)
  ηext : ℝ
  CE : ℝ
  exterior : ExteriorWitness Ke G.R₀ G.R₁ Bq ηext CE
  ηcap : ℝ
  ηcap_pos : 0 < ηcap
  ηbroad : ℝ
  ηbroad_pos : 0 < ηbroad
  /-- The bound for the length of the interval of physical labels. -/
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  /-- The common constant of the estimates. -/
  a : ℝ
  le_a : G.comparisons.K ≤ a

namespace DomainNumbers

variable {G : FullChoices.{u} p} (N : DomainNumbers G)

/-- The numbers `K`, `A`, `A₀` and the prefactor of the full parameters are at least one. -/
theorem _root_.Curvature.Aggregation.PrefixData.FullChoices.one_le (G : FullChoices.{u} p) :
    1 ≤ G.comparisons.K ∧ G.comparisons.K ≤ G.comparisons.A ∧ 1 ≤ G.comparisons.A₀ ∧
      1 ≤ G.comparisons.prefactor := by
  have h₁ : 1 ≤ G.comparisons.K := G.comparisons.spec.1.2.2.2.2.1
  have h₂ := (mul_le_mul_of_nonneg_left (le_max_left 1 (√G.comparisons.K * G.comparisons.Ca))
    (zero_le_four (α := ℝ))).trans G.comparisons.prefactor_ge
  exact ⟨h₁,G.comparisons.K_le_A₀.trans G.comparisons.A₀_le_A,h₁.trans G.comparisons.K_le_A₀,
    by linarith⟩

theorem one_le_a : 1 ≤ N.a := G.one_le.1.trans N.le_a

/-- The constants of the products. The chord, comparison and section constants are `K`, both bases
of the caps are `A`, and all prefactors which are not part of the parameters are `a`. -/
def products : ProductConstants := G.productConstants N.ℓ N.le_a (Raff := 3/2) (by norm_num)

/-- The aperture of the caps is at most the threshold of the angular tests and at most `c_F`. -/
theorem _root_.Curvature.Aggregation.PrefixData.FullChoices.aperture_small
    (G : FullChoices.{u} p) : G.cap.caps.c ≤ G.tests.c ∧
      G.cap.caps.c ≤ G.cF := by
  obtain ⟨⟨-,h,-⟩,-⟩ := G.cap.spec
  exact ⟨h.trans (min_le_left _ _),h.trans ((min_le_right _ _).trans (min_le_left _ _))⟩

/-- The restricted angular witnesses with the aperture threshold `min(c_{*,0},c_F)`. -/
def _root_.Curvature.Aggregation.PrefixData.FullChoices.apertureTests (G : FullChoices.{u} p) :
    AngularTests := G.restricted.withAperture (c := min G.tests.c G.cF)
  (lt_min G.tests.c_pos (G.cap.caps.c_mem.1.trans_le G.aperture_small.2))

/-- The choices of the optical preparation over the full parameters, with the assembly, the caps and
the restricted angular witnesses of the parameters. -/
def optical : PreparedChoices p :=
  { G.choices.signed with
    assembly := G.assembly
    seed_eq := G.seed_eq
    radius_eq := (congrArg (·.R) G.exterior_eq).trans G.choices.output
    cutoff_eq := congrArg (·.ι) G.exterior_eq
    Raff := 3/2
    one_le_Raff := by norm_num
    Ke := N.Ke
    one_le_Ke := N.one_le_Ke
    Bq := N.Bq
    one_le_Bq := N.one_le_Bq
    exteriorCutoff := N.cutoff
    ηext := N.ηext
    CE := N.CE
    exterior := N.exterior
    labelLength := N.ℓ
    labelLength_pos := N.ℓ_pos
    tests := G.apertureTests
    powers_eq := rfl
    tests_le := min_le_right _ _
    ηcap := N.ηcap
    ηcap_pos := N.ηcap_pos
    ηbroad := N.ηbroad
    ηbroad_pos := N.ηbroad_pos
    Kf := G.comparisons.K
    Kch := G.comparisons.K
    base := G.comparisons.A
    K₁ := N.a
    face_le := N.le_a
    diameter := G.cap.diameter
    aperture_le := le_min G.aperture_small.1 G.aperture_small.2
    margins :=
      { one_le := G.one_le.1
        chord := le_rfl
        base := G.one_le.2.1
        small := G.margins.small
        degree := G.margins.degree }
    products := N.products
    section_eq := rfl
    affine_eq := rfl
    chord_eq := rfl
    base_eq := rfl
    bound_eq := rfl
    length_eq := rfl
    separation_eq := G.cap.r_eq.symm }

/-- The choices of both prepared fields over the full parameters. -/
def fields : FieldChoices G.choices := ⟨N.optical,rfl,G.exterior_eq,rfl,rfl⟩

/-- The prepared choices keep the numbers, the tests, the caps and the constants of the products. -/
theorem fields_spec : N.fields.prepared = N.optical ∧
    N.fields.prepared.toPrefixChoices = G.choices.signed ∧ N.fields.optical.Bq = N.Bq ∧
    N.fields.optical.assembly = G.assembly ∧ N.fields.optical.products = N.products ∧
    N.fields.optical.products.Kf = G.comparisons.K ∧
    ∃ h : 0 < min G.tests.c G.cF, N.fields.optical.tests = G.restricted.withAperture h :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,_,rfl⟩

end DomainNumbers
end Curvature.Aggregation.PrefixDomain
