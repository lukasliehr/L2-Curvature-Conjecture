import Curvature.Aggregation.PrefixData.Enlarge

/-!
# The parameters of the full prefix

Definition `st:fd147-3:parameters`. After the parameters of `D₁` one fixes `H ≥ 2` and `K_sh ≥ 1`
for the individual estimates on all sufficiently small data in `D₁`, then `K ≥ H` above twice the
angular bases, the angular prefactor `C_a`, the centre prefactor `C_full = √K C_a`, the transport
base `A₀ ≥ K` with its prefactor, and `A ≥ A₀`. The caps with their three further tests come last.
The result contains the cap parameters of field (4), so its data are the prefixes `D`.
-/

open Metric Set
open scoped ENNReal
noncomputable section

universe u v

namespace Curvature.Aggregation.PrefixData

open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The numbers of the full prefix which precede the aperture, the diameter and the partition. -/
structure Comparisons (C : IndividualChoices p) where
  /-- The common number of the individual estimates, and the separate number of the Borel split and
  the cutoff. The guarantee concerns all sufficiently small data in `D₁`. -/
  H : ℝ
  two_le_H : 2 ≤ H
  Ksh : ℝ
  one_le_Ksh : 1 ≤ Ksh
  individual : C.Small.{u} fun X D κ => IndividualEstimates X D κ (one_le_two.trans two_le_H) Ksh
  K : ℝ
  H_le : H ≤ K
  /-- `2max(B₀,C₁e^{K_ray}) ≤ K`. The two lists have the same bases. -/
  bases_le : 2 * max C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr) ≤ K
  /-- The prefactor of the fixed-time and ray estimates for the larger list. -/
  Ca : ℝ
  one_le_Ca : 1 ≤ Ca
  prefactors_le : max C.tests.fixed C.tests.ray ≤ Ca
  /-- The base and the prefactor of the radial inputs of the transport data. -/
  A₀ : ℝ
  K_le_A₀ : K ≤ A₀
  prefactor : ℝ
  prefactor_ge : 4 * max 1 (√K * Ca) ≤ prefactor
  /-- A bound for the half-sector estimates, at least the constant of the torsion estimate. -/
  half : ℝ
  half_ge : C.tests.half ≤ half
  A : ℝ
  A₀_le_A : A₀ ≤ A
  half_le_A : half ≤ A

namespace Comparisons

variable {C : IndividualChoices p} (F : Comparisons.{u} C)

/-- The prefactor `C_full = √K C_a` of the centre estimates in the graph labels with `dv dy`. -/
def Cfull : ℝ := √F.K * F.Ca

/-- The order `2 ≤ H ≤ K ≤ A₀ ≤ A`, so `K ≥ 1` and `max(K,A₀) = A₀`. The prefactors satisfy
`C_a ≤ C_full`, and `4max(1,C_full)` is at most the prefactor of the transport data. The bases at
every size up to one are at most `K/2`, hence at most `A₀` and `A`. The torsion constant of the
half-sector estimates is at most `A`. -/
theorem spec : (2 ≤ F.H ∧ F.H ≤ F.K ∧ F.K ≤ F.A₀ ∧ F.A₀ ≤ F.A ∧ 1 ≤ F.K ∧ max F.K F.A₀ = F.A₀) ∧
    (1 ≤ F.Ca ∧ F.Ca ≤ F.Cfull ∧ 4 * max 1 F.Cfull ≤ F.prefactor) ∧
    (C.tests.fixed ≤ F.Ca ∧ C.tests.ray ≤ F.Ca) ∧
    (C.tests.B₀ ≤ F.K / 2 ∧ ∀ η ≤ (1:ℝ), C.tests.C₁ * Real.exp (C.tests.Kr * η) ≤ F.K / 2) ∧
    C.tests.half ≤ F.A := by
  have h₁ : 1 ≤ F.K := (one_le_two.trans F.two_le_H).trans F.H_le
  have h₂ : max C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr) ≤ F.K / 2 := by
    linarith [F.bases_le]
  refine ⟨⟨F.two_le_H,F.H_le,F.K_le_A₀,F.A₀_le_A,h₁,max_eq_right F.K_le_A₀⟩,
    ⟨F.one_le_Ca,le_mul_of_one_le_left (zero_le_one.trans F.one_le_Ca)
      (Real.one_le_sqrt.mpr h₁),F.prefactor_ge⟩,max_le_iff.mp F.prefactors_le,
    ⟨(le_max_left _ _).trans h₂,fun η hη => le_trans ?_ ((le_max_right _ _).trans h₂)⟩,
    F.half_ge.trans F.half_le_A⟩
  have h₃ := zero_le_one.trans C.tests.one_le_C₁
  have h₄ : C.tests.Kr * η ≤ C.tests.Kr :=
    mul_le_of_le_one_right (zero_le_one.trans C.tests.one_le_Kr) hη
  gcongr

/-- The same number `K ≥ H` covers the individual estimates of the small data in `D₁`, below the
same size threshold. -/
theorem covered : C.Small.{u} fun X D κ => IndividualEstimates X D κ F.spec.1.2.2.2.2.1 F.Ksh := by
  obtain ⟨η₀,h₀,h⟩ := F.individual
  exact ⟨η₀,h₀,fun X D κ hX => (h X D κ hX).mono F.H_le le_rfl⟩

/-- The comparisons and bases as the numbers of field (4). The number `H` bounds the chord, section
and analytic comparisons. The bases are those of the angular, fixed-time, ray, transport and
half-sector estimates, and the radius bounds are `min(c_{*,0},c_F)`, the shear bound and `1/512`. -/
def capBounds : CapBounds where
  chord := F.H
  sect := F.H
  analytic := F.H
  angular := max C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr)
  slice := C.tests.B₀
  ray := C.tests.C₁ * Real.exp C.tests.Kr
  transport := F.A₀
  half := F.half
  cAngular := min C.tests.c C.cF
  cShear := C.cShear
  cSeparation := 1/512
  radius_pos := ⟨lt_min C.tests.c_pos (aperture_pos C.assembly C.size_nonneg),C.cShear_pos,
    by norm_num⟩

theorem capBounds_le : F.capBounds.comparison ≤ F.K ∧ F.capBounds.base ≤ F.A ∧
    F.capBounds.radius = C.ceiling := by
  have h := F.spec
  have h₁ : F.K / 2 ≤ F.A := by linarith [h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2.1]
  have h₂ : C.tests.B₀ ≤ F.A := h.2.2.2.1.1.trans h₁
  have h₃ : C.tests.C₁ * Real.exp C.tests.Kr ≤ F.A := by
    simpa only [mul_one] using (h.2.2.2.1.2 1 le_rfl).trans h₁
  exact ⟨max_le F.H_le (max_le F.H_le F.H_le),max_le (max_le h₂ h₃)
    (max_le h₂ (max_le h₃ (max_le F.A₀_le_A F.half_le_A))),rfl⟩

end Comparisons

/-- **Definition** `st:fd147-3:parameters`, the parameters of the full prefix `D`. The aperture
satisfies the radius tests of `D₁`, `c_* ≤ min(1/8,(128K²)⁻¹)` and the two further tests. The
separation factor, the macrocap count and the cap systems are fixed. -/
structure FullChoices (p : Parameters A) extends IndividualChoices p where
  comparisons : Comparisons.{u} toIndividualChoices
  cap : IndividualCaps toIndividualChoices
  aperture : cap.caps.c ≤ (128 * comparisons.K^2)⁻¹
  margin : 6 * (2 * max 1 (max comparisons.A comparisons.K)) * cap.caps.c / cap.caps.r ≤
    (100 * comparisons.K^3)⁻¹
  diameter : comparisons.K * (cap.caps.d₀ + 4 * cap.caps.c) ≤ 1

namespace FullChoices

variable (C : FullChoices.{u} p)

/-- The cap parameters of field (4). -/
def capParameters : CapParameters C.comparisons.capBounds where
  K := C.comparisons.K
  A := C.comparisons.A
  one_le_K := C.comparisons.spec.1.2.2.2.2.1
  K_le_A := C.comparisons.K_le_A₀.trans C.comparisons.A₀_le_A
  comparisons := C.comparisons.capBounds_le.1
  bases := C.comparisons.capBounds_le.2.1
  caps := C.cap.caps
  radius := C.cap.radius.trans_eq C.comparisons.capBounds_le.2.2.symm
  aperture := C.aperture
  margin := le_trans (le_of_eq (by ring)) C.margin
  diameter := C.diameter
  system := C.cap.system

/-- The parameters of the prefix inputs of `st:zp-s147:prefix-data`, with all four fields. -/
def choices : Choices p C.comparisons.capBounds := ⟨C.toBaseChoices,C.capParameters⟩

/-- An input at these parameters is a selected prefix with the base choices of `D₀`. -/
theorem input_eq (μ : Multipliers C.low) (ε : ℝ) :
    Input.{u} C.choices μ ε = Base.{u} C.toBaseChoices μ ε := rfl

/-- The signed prefixes of the inputs have the constant `K` and the caps of the parameters. -/
theorem signed_eq : C.choices.signed =
    C.signedChoices C.comparisons.spec.1.2.2.2.2.1 C.cap.caps := rfl

/-- The buffer choices of field (4) have the list `{-3,…,3}` of the restricted witnesses, the
threshold `r_*` and a diameter of at most `d_in`. -/
theorem toBuffer_spec : C.capParameters.toBuffer.powers = C.restricted.powers ∧
    C.capParameters.toBuffer.r = C.r ∧ C.capParameters.toBuffer.d₀ ≤ C.tests.dIn := by
  refine ⟨Finset.ext fun a => ?_,C.cap.r_eq,C.cap.diameter⟩
  refine Iff.trans ?_ (mem_lapseList (a := a)).symm
  simp [CapParameters.toBuffer,lapsePowers]

/-- A property of the small data in `D₁` holds on the small data in `D`, whose caps are fixed by the
parameters. The size threshold is the same. -/
theorem small_of_individual {C : FullChoices.{v} p} {P : ∀ {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε), Domain C.toDomainChoices X →
      IndividualCaps C.toIndividualChoices → Prop} (h : C.toIndividualChoices.Small P) :
    C.toDomainChoices.Small fun X D => P X D C.cap := by
  obtain ⟨η₀,h₀,h⟩ := h
  exact ⟨η₀,h₀,fun X D hX => h X D C.cap hX⟩

/-- The individual estimates hold with the number `K` on all sufficiently small data in `D`. -/
theorem individual : C.toDomainChoices.Small.{u} fun X D => IndividualEstimates X D C.cap
    C.comparisons.spec.1.2.2.2.2.1 C.comparisons.Ksh :=
  small_of_individual C.comparisons.covered

/-- The numerical margins of the individual fields with `K_f = H` and `K_ch = K`. -/
theorem margins : Margins C.cap.caps C.comparisons.H C.comparisons.K C.comparisons.A where
  one_le := one_le_two.trans C.comparisons.two_le_H
  chord := C.comparisons.H_le
  base := C.comparisons.K_le_A₀.trans C.comparisons.A₀_le_A
  small := C.aperture
  degree := C.margin

/-- The tests on the aperture: `c_* ≤ min(1/8,(128K²)⁻¹)`, the degree-four margin and
`K(d₀+4c_*) ≤ 1`, in addition to the radius tests of `D₁`. -/
theorem tests_spec : C.cap.caps.c ≤ min (1/8) (128 * C.comparisons.K^2)⁻¹ ∧
    6 * (2 * max 1 (max C.comparisons.A C.comparisons.K)) * C.cap.caps.c / C.cap.caps.r ≤
      (100 * C.comparisons.K^3)⁻¹ ∧
    C.comparisons.K * (C.cap.caps.d₀ + 4 * C.cap.caps.c) ≤ 1 ∧ C.cap.caps.r = C.r ∧
    C.cap.caps.c ≤ C.ceiling ∧ C.cap.caps.d₀ ≤ C.tests.dIn :=
  ⟨le_min C.cap.caps.c_mem.2 C.aperture,C.margin,C.diameter,C.cap.r_eq,C.cap.radius,
    C.cap.diameter⟩

end FullChoices

/-- For every number `H ≥ 2` which serves the individual estimates of small data in `D₁` the numbers
`K,C_a,A₀`, the prefactor and `A` can be any numbers above the bounds, with any bound for the
half-sector estimates. -/
theorem exists_comparisons (C : IndividualChoices p) {H Ksh : ℝ} (h₂ : 2 ≤ H) (hs : 1 ≤ Ksh)
    (h : C.Small.{u} fun X D κ => IndividualEstimates X D κ (one_le_two.trans h₂) Ksh)
    {K Ca A₀ B a half : ℝ} (hK : H ≤ K)
    (hb : 2 * max C.tests.B₀ (C.tests.C₁ * Real.exp C.tests.Kr) ≤ K)
    (hC : max 1 (max C.tests.fixed C.tests.ray) ≤ Ca) (h₀ : K ≤ A₀)
    (hB : 4 * max 1 (√K * Ca) ≤ B) (hA : A₀ ≤ a) (hh₀ : C.tests.half ≤ half) (hh : half ≤ a) :
    ∃ F : Comparisons.{u} C, F.H = H ∧ F.Ksh = Ksh ∧ F.K = K ∧ F.Ca = Ca ∧ F.A₀ = A₀ ∧
      F.prefactor = B ∧ F.A = a ∧ F.half = half :=
  ⟨⟨H,h₂,Ksh,hs,h,K,hK,hb,Ca,(le_max_left _ _).trans hC,(le_max_right _ _).trans hC,A₀,h₀,B,hB,
    half,hh₀,a,hA,hh⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- After the comparisons, the aperture, the diameter `min(d_in,1/(4K))`, any separation factor and
the cap systems exist. For `d_in = 1/4` the diameter is `1/(4K)`. -/
theorem exists_fullChoices (C : IndividualChoices p) (F : Comparisons.{u} C) {c₀ : ℝ}
    (hc : c₀ ∈ Ioc (0:ℝ) 1) : ∃ E : FullChoices.{u} p, ∃ h : E.toIndividualChoices = C,
      h ▸ E.comparisons = F ∧ E.cap.caps.c₀ = c₀ ∧
        E.cap.caps.d₀ = min C.tests.dIn (1 / (4*F.K)) := by
  have hK := F.spec.1.2.2.2.2.1
  have hK₀ : 0 < F.K := zero_lt_one.trans_le hK
  obtain ⟨a,ha,ha',hm⟩ := Margins.exists_aperture (one_le_two.trans F.two_le_H) F.H_le
    (F.K_le_A₀.trans F.A₀_le_A) C.one_le_r
    (lt_min C.ceiling_pos (by positivity : 0 < 3 / (16*F.K)))
  have hd : min C.tests.dIn (1 / (4*F.K)) ∈ Ioc 0 C.tests.dIn :=
    ⟨lt_min C.tests.dIn_mem.1 (by positivity),min_le_left _ _⟩
  obtain ⟨κ,e₁,e₂,e₃,e₄⟩ := IndividualCaps.exists_caps (C := C)
    ⟨ha.1,ha'.trans (min_le_left _ _)⟩ hc hd
  have M := hm κ.caps e₄ e₁.le
  refine ⟨⟨C,F,κ,M.small,M.degree,?_⟩,rfl,rfl,e₂,e₃⟩
  rw [e₁,e₃]
  have h₁ : a ≤ 3 / (16*F.K) := ha'.trans (min_le_right _ _)
  calc F.K * (min C.tests.dIn (1 / (4*F.K)) + 4*a)
      ≤ F.K * (1 / (4*F.K) + 4*(3 / (16*F.K))) := by
        have := min_le_right C.tests.dIn (1 / (4*F.K))
        gcongr
    _ = 1 := by field_simp; norm_num

end Curvature.Aggregation.PrefixData
