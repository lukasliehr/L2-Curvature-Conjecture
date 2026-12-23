import Curvature.Aggregation.Prepared.Domain

/-!
# The choices of the prepared fields

Definition `st:zp-s147:prefix-fields`, the numbers which precede the multipliers and the datum. The
prepared choices of the signed domain determine the choices of the physical error input, with the
same angular tests, exterior witnesses, cutoff and cap constants. The choices of both fields belong
to the signed prefixes of a selected prefix. They keep its exterior constants, cutoffs and profiles,
its chord constant `K` and its base `A`. One real bound `C ≥ 1` dominates the finitely many estimate
constants without an index. The weights with the lapse powers `a`, the bases and all thresholds are
retained.
-/

open Set
noncomputable section

namespace Curvature.Aggregation

open Initial.Annulus (Parameters)
open Optical.Buffer (AssemblyChoices aperture)
open Optical.Lapse.FixedExterior (ExteriorCutoff)
open PrefixData (Choices)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace PreparedChoices

variable (E : PreparedChoices p)

/-- The numbers of the physical tests. The thresholds `h_*`, `η_*`, `c_{*,0}` and the constants
`C_sym`, `C_wt`, `C_part` are those of the angular tests, `C_wt` at the power zero, and `c_F` is the
radius bound of the prepared buffers. -/
def testConstants : TestConstants where
  dIn := E.tests.dIn
  dIn_mem := E.tests.dIn_mem
  h := E.tests.h
  h_pos := E.tests.h_pos
  η := E.tests.η
  η_pos := E.tests.η_pos
  c := E.tests.c
  c_pos := E.tests.c_pos
  cF := aperture E.assembly.toPreparation E.assembly.I₀
  cF_pos := E.aperture_mem.1.1.trans_le E.aperture_mem.1.2
  sym := E.tests.sym
  wt := E.tests.weight 0
  part := E.tests.fixed

/-- The fixed choices of the physical error input for the choices of the signed domain. The prefix,
the caps, `K_e`, `B_q`, the cutoff `1 - χ₀` and the exterior witnesses are the same. -/
def physical : PhysicalChoices p where
  toPrefixChoices := E.toPrefixChoices
  tests := E.testConstants
  diameter := E.diameter
  aperture := le_min (E.aperture_le.trans E.tests_le) E.aperture_le
  Ke := E.Ke
  one_le_Ke := E.one_le_Ke
  Bq := E.Bq
  one_le_Bq := E.one_le_Bq
  cutoff := E.exteriorCutoff
  ηe := E.ηext
  Ce := E.CE
  witness := E.exterior

/-- The threshold `η_sym` of the physical tests is at least `η₀`, and `C_phys^ang` dominates the
three constants of the tests. -/
theorem physical_spec : E.η₀ ≤ E.physical.tests.ηsym ∧ 1 ≤ E.physical.tests.phys ∧
    2 * E.tests.sym ≤ E.physical.tests.phys ∧ 2 * E.tests.weight 0 ≤ E.physical.tests.phys ∧
      E.tests.fixed ≤ E.physical.tests.phys :=
  ⟨le_min E.η₀_spec.2.2.1 E.η₀_spec.2.1,E.physical.tests.one_le_phys,E.physical.tests.le_phys⟩

/-- The same choices over an equal record of prefix choices. -/
def over {Q : PrefixChoices p} (h : E.toPrefixChoices = Q) : PreparedChoices p where
  toPrefixChoices := Q
  assembly := E.assembly
  seed_eq := h ▸ E.seed_eq
  radius_eq := h ▸ E.radius_eq
  cutoff_eq := h ▸ E.cutoff_eq
  Raff := E.Raff
  one_le_Raff := E.one_le_Raff
  Ke := E.Ke
  one_le_Ke := E.one_le_Ke
  Bq := E.Bq
  one_le_Bq := E.one_le_Bq
  exteriorCutoff := h ▸ E.exteriorCutoff
  ηext := E.ηext
  CE := E.CE
  exterior := h ▸ E.exterior
  labelLength := E.labelLength
  labelLength_pos := E.labelLength_pos
  tests := E.tests
  powers_eq := E.powers_eq
  tests_le := E.tests_le
  ηcap := E.ηcap
  ηcap_pos := E.ηcap_pos
  ηbroad := E.ηbroad
  ηbroad_pos := E.ηbroad_pos
  Kf := E.Kf
  Kch := E.Kch
  base := E.base
  K₁ := E.K₁
  face_le := E.face_le
  diameter := h ▸ E.diameter
  aperture_le := h ▸ E.aperture_le
  margins := h ▸ E.margins
  products := E.products
  section_eq := E.section_eq
  affine_eq := E.affine_eq
  chord_eq := E.chord_eq
  base_eq := E.base_eq
  bound_eq := E.bound_eq
  length_eq := E.length_eq
  separation_eq := h ▸ E.separation_eq

/-- Nothing is changed. -/
theorem over_eq {Q : PrefixChoices p} (h : E.toPrefixChoices = Q) : E.over h = E := by
  subst h
  rfl

/-- The number `B ≥ 1` is a common upper bound for the estimate constants without an index. These
are the constants of the shear, torsion, symbol, fixed-time and ray estimates of field (1), the
bounds `K_f ≤ K₁` and the exterior constant `C_E` of the fields (2) and (3), the length of the label
interval and the prefactors of the caps and products of field (4), and `C_phys^ang`. The weights
`C_a` of the powers `a`, the bases `B₀,C₁,K_ray,A₀,A`, the comparisons `K_ch,K_tr,K_e` and all
thresholds and radii are kept as they are. -/
structure IsBound (B : ℝ) : Prop where
  one_le : 1 ≤ B
  angular : E.tests.shear ≤ B ∧ E.tests.half ≤ B ∧ E.tests.sym ≤ B ∧ E.tests.fixed ≤ B ∧
    E.tests.ray ≤ B
  faces : E.Kf ≤ B ∧ E.K₁ ≤ B ∧ E.CE ≤ B
  products : E.labelLength ≤ B ∧ E.products.single.C ≤ B ∧ E.products.C ≤ B ∧
    E.products.Kb ≤ B ∧ E.products.Ksh ≤ B ∧ E.products.C₀ ≤ B ∧ E.products.Csec ≤ B
  physical : E.physical.tests.phys ≤ B

/-- A common bound exists, since the constants are finitely many. It depends on the choices only. -/
theorem exists_bound : ∃ B, E.IsBound B := by
  obtain ⟨B,hB⟩ := Finset.exists_le ({1,E.tests.shear,E.tests.half,E.tests.sym,E.tests.fixed,
    E.tests.ray,E.Kf,E.K₁,E.CE,E.labelLength,E.products.single.C,E.products.C,E.products.Kb,
    E.products.Ksh,E.products.C₀,E.products.Csec,E.physical.tests.phys} : Finset ℝ)
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq] at hB
  obtain ⟨h₁,a₁,a₂,a₃,a₄,a₅,f₁,f₂,f₃,p₁,p₂,p₃,p₄,p₅,p₆,p₇,h₂⟩ := hB
  exact ⟨B,h₁,⟨a₁,a₂,a₃,a₄,a₅⟩,⟨f₁,f₂,f₃⟩,⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇⟩,h₂⟩

variable {E} in
/-- A larger number is also a common bound. -/
theorem IsBound.mono {B B' : ℝ} (h : E.IsBound B) (hB : B ≤ B') : E.IsBound B' := by
  obtain ⟨h₁,⟨a₁,a₂,a₃,a₄,a₅⟩,⟨f₁,f₂,f₃⟩,⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇⟩,h₂⟩ := h
  exact ⟨h₁.trans hB,⟨a₁.trans hB,a₂.trans hB,a₃.trans hB,a₄.trans hB,a₅.trans hB⟩,
    ⟨f₁.trans hB,f₂.trans hB,f₃.trans hB⟩,⟨p₁.trans hB,p₂.trans hB,p₃.trans hB,p₄.trans hB,
      p₅.trans hB,p₆.trans hB,p₇.trans hB⟩,h₂.trans hB⟩

end PreparedChoices

/-- The parameters of the fields (1) and (4) of a prepared selected prefix. They are prepared
choices for the signed prefixes of the choices `C` with the exterior constants and cutoffs of `C`.
The seed with its heat profile is the one of `C` by `seed_eq`. The common chord constant and the
base are `K` and `A` of the caps of `C`. -/
structure FieldChoices {b : PrefixData.CapBounds} (C : Choices p b) where
  optical : PreparedChoices p
  signed_eq : optical.toPrefixChoices = C.signed
  exterior_eq : optical.assembly.toExteriorChoices = C.ext
  chord_eq : optical.Kch = C.cap.K
  base_eq : optical.base = C.cap.A

namespace FieldChoices

variable {b : PrefixData.CapBounds} {C : Choices p b} (E : FieldChoices C)

/-- The choices of the signed domain, over the prefix choices of `C`. -/
def prepared : PreparedChoices p := E.optical.over E.signed_eq

/-- The choices of the physical error input, over the prefix choices of `C`. -/
def physical : PhysicalChoices p := E.prepared.physical

/-- The choices of the two fields are those of the given parameters. -/
theorem prepared_eq : E.prepared = E.optical ∧ E.physical = E.optical.physical :=
  ⟨E.optical.over_eq E.signed_eq,congrArg _ (E.optical.over_eq E.signed_eq)⟩

/-- The prefixes of both fields are the signed prefixes of `C`. The assembly has the exterior
constants, the cutoffs and the seed of the buffers of `C`, and the caps are those of `C`. The chord
constant `K` dominates the section bound `K_f`, and `A` dominates `K`. -/
theorem common : (E.prepared.toPrefixChoices = C.signed ∧ E.physical.toPrefixChoices = C.signed) ∧
    (E.prepared.assembly.toPreparation = C.buffer ∧ E.prepared.assembly.R = C.R ∧
      E.prepared.assembly.ι = C.χ₀ ∧ E.prepared.assembly.ϑ = C.ϑ) ∧
    E.prepared.caps = C.cap.caps ∧ E.prepared.Kch = C.cap.K ∧ E.prepared.base = C.cap.A ∧
      E.prepared.Kf ≤ C.cap.K ∧ C.cap.K ≤ C.cap.A := by
  have h : E.prepared.assembly.toPreparation = C.buffer := by
    have h₁ : E.prepared.assembly.toExteriorChoices = C.ext := E.exterior_eq
    have h₂ : E.prepared.assembly.seed = C.low.choices.seed := E.prepared.seed_eq
    rw [show E.prepared.assembly.toPreparation =
      ⟨E.prepared.assembly.toExteriorChoices,E.prepared.assembly.seed⟩ from rfl,h₁]
    exact congrArg _ h₂
  exact ⟨⟨rfl,rfl⟩,⟨h,congrArg (·.R) E.exterior_eq,congrArg (·.ι) E.exterior_eq,
    congrArg (·.ϑ) E.exterior_eq⟩,rfl,E.chord_eq,E.base_eq,
    E.prepared.margins.chord.trans_eq E.chord_eq,C.cap.K_le_A⟩

/-- The number `B` is a common upper bound for the estimate constants of both fields. -/
def IsBound (B : ℝ) : Prop := E.prepared.IsBound B

theorem exists_bound : ∃ B, E.IsBound B := E.prepared.exists_bound

/-- The parameters exist for the assembly choices with the exterior constants and the seed of `C`,
every `K_e ≥ 1`, every bound `B_q ≥ 1` of the exterior cutoff `1 - χ₀`, all angular tests at the
powers `-3,…,3` which allow the caps of `C`, and all constants of the products with `K_ch = K`, the
base `A` and the threshold `r_*` of `C`. If the aperture `c_*` of the caps is at most `c_F`, then
the threshold of the tests for the aperture is replaced by its minimum with `c_F`, and the other
numbers of the tests are kept. The witnesses of the exterior lemma are chosen last. -/
theorem exists_choices (C : Choices p b) (P : AssemblyChoices p) (hP : P.toExteriorChoices = C.ext)
    (hs : P.seed = C.low.choices.seed) {Ke Bq ηc ηb : ℝ} (he : 1 ≤ Ke) (hq : 1 ≤ Bq)
    (hcut : ExteriorCutoff (normalEnd C.R₀) Bq C.R₁ fun x => ((1 - C.χ₀ x : ℝ) : ℂ))
    (hηc : 0 < ηc) (hηb : 0 < ηb) (T : AngularTests) (hT : T.powers = lapseList)
    (hd : C.cap.caps.d₀ ≤ T.dIn) (hc : C.cap.caps.c ≤ T.c)
    (ha : C.cap.caps.c ≤ aperture P.toPreparation P.I₀) (m : ProductConstants)
    (hK : m.K = C.cap.K) (hA : m.A = C.cap.A) (hr : m.r₀ = C.cap.caps.r) (hℓ : 0 < m.ℓ)
    (hf : m.Kf ≤ m.K₁) : ∃ E : FieldChoices C, E.optical.assembly = P ∧ E.optical.Ke = Ke ∧
      E.optical.Bq = Bq ∧ E.optical.ηcap = ηc ∧ E.optical.ηbroad = ηb ∧
      E.optical.tests = T.withAperture (lt_min T.c_pos (C.cap.caps.c_mem.1.trans_le ha)) ∧
        E.optical.products = m := by
  obtain ⟨ηe,CE,hw⟩ := exists_exteriorWitness he C.signed.one_le_R₀ C.signed.lt_R₁ hq
  exact ⟨⟨{ C.signed with
    assembly := P
    seed_eq := hs
    radius_eq := (congrArg (·.R) hP).trans C.output
    cutoff_eq := congrArg (·.ι) hP
    Raff := m.Raff
    one_le_Raff := m.one_le_Raff
    Ke := Ke
    one_le_Ke := he
    Bq := Bq
    one_le_Bq := hq
    exteriorCutoff := hcut
    ηext := ηe
    CE := CE
    exterior := hw
    labelLength := m.ℓ
    labelLength_pos := hℓ
    tests := T.withAperture (lt_min T.c_pos (C.cap.caps.c_mem.1.trans_le ha))
    powers_eq := hT
    tests_le := min_le_right _ _
    ηcap := ηc
    ηcap_pos := hηc
    ηbroad := ηb
    ηbroad_pos := hηb
    Kf := m.Kf
    Kch := m.K
    base := m.A
    K₁ := m.K₁
    face_le := hf
    diameter := hd
    aperture_le := le_min hc ha
    margins :=
      { one_le := m.one_le_Kf
        chord := m.Kf_le
        base := m.K_le_A
        small := hK ▸ C.cap.aperture
        degree := by
          rw [hA,hK]
          exact C.cap.degree_margin }
    products := m
    section_eq := rfl
    affine_eq := rfl
    chord_eq := rfl
    base_eq := rfl
    bound_eq := rfl
    length_eq := rfl
    separation_eq := hr },rfl,hP,hK,hA⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end FieldChoices
end Curvature.Aggregation
