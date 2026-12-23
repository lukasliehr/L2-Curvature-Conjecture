import Curvature.Aggregation.PreparedPrefix.Angular
import Curvature.Aggregation.PreparedPrefix.Fields

/-!
# The physical input of a prepared prefix

Lemma `st:fd147-1:angular` for the fields of `st:p1-pullback:domain`. A prepared prefix on the
branch `u₋` with `η = C₀Mε` and actual size at most `ε` has a prepared buffer with its cap, pair,
frame and tests, so it is a datum of `st:fm147-2:physical-data` with the same adapted frame, chart
size and exterior sequence. Consequently the two prepared signed prefixes of an input determine a
preparation of `st:zp-s147:prefix-fields`, and field (4) of that definition needs no further
hypotheses.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical.Buffer (AngularCap CapChoices Preparation PreparedBuffer aperture)
open Optical.NormalData (Sign minus plus)
open Optical.PhaseSlab (slabVolume)
open PrefixData (Choices Input)
open Spectral (Datum annulus)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The records of the angular tests and the records of the physical input have the same choices,
since the list of the tests is `-3,…,3`. -/
theorem PreparedChoices.physical_capChoices (E : PreparedChoices p) :
    E.capChoices E.tests = E.physical.capChoices := by
  have h : E.tests.powers = lapseList := E.powers_eq
  simp only [PhysicalChoices.capChoices,OpticalChoices.capChoices,AngularTests.capChoices,
    CapChoices.mk.injEq]
  exact ⟨h,rfl,rfl⟩

namespace PreparedData

variable {E : PreparedChoices p} {S η : ℝ} {X : SignedPrefix E.toPrefixChoices S η}
    (d : PreparedData E X) (hb : X.branch = minus) {M C₀ ϵ : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C₀)
    (hϵ : 0 < ϵ) (hη : η = C₀ * M * ϵ) (hi : X.inputSize ≤ ϵ)

/-- The data of the physical input up to field (1) for a prepared prefix on the branch `u₋`. The
frame is the one of field (1) of the domain, and the exterior sequence is the one of field (2). -/
def physicalInput : PhysicalInput E.physical S η where
  toSignedPrefix := X
  M := M
  C₀ := C₀
  ϵ := ϵ
  one_le_M := hM
  one_le_C₀ := hC
  ϵ_pos := hϵ
  η_eq := hη
  branch_eq := hb
  frame := d.frame
  input_le := hi
  E := d.faces.exterior.choose
  envelope := d.faces.exterior.choose_spec.envelope
  exterior := by
    have h : X.phase.u = X.datum.u minus := funext fun z => by
      rw [SignedPrefix.phase,hb]
      exact increasing_minus X.datum z
    rw [← h]
    exact d.faces.exterior.choose_spec.bounds

/-- The prepared buffer of field (1) of the domain has the cap, the pair and the frame of the
prefix. -/
def physicalBuffer : (d.physicalInput hb hM hC hϵ hη hi).Buffer d.h where
  P := E.assembly.toPreparation
  radius_eq := E.radius_eq
  cutoff_eq := E.cutoff_eq
  I₀ := E.assembly.I₀
  aperture_eq := rfl
  buffer := d.sectors.input.buffer
  cap_eq := d.sectors.cap_eq
  slab := d.sectors.slab
  phases := d.sectors.phases
  frame_eq _ _ _ := rfl

/-- The estimates of the records in field (1) of the domain are the hypotheses of the lemma. -/
theorem physicalEstimates : (d.physicalBuffer hb hM hC hϵ hη hi).Estimates := by
  let K := d.physicalBuffer hb hM hC hϵ hη hi
  have key : ∀ F : CapChoices, E.capChoices E.tests = F → ∀ (j : ℕ)
      (R : AngularCap E.assembly.toPreparation F S d.h η E.assembly.I₀ E.caps.c j),
      R.toPreparedBuffer = d.sectors.input.buffer → R.SymbolEstimates E.tests.sym E.tests.weight ∧
        R.FixedEstimates E.tests.fixed E.tests.B₀ := by
    rintro _ rfl j ⟨R,h₁,h₂,h₃⟩ rfl
    exact ⟨d.angular.symbols j,d.angular.fixed j⟩
  have hR (j : ℕ) := key _ E.physical_capChoices j (K.record j) rfl
  refine ⟨⟨E.tests.weight,rfl,fun j => (hR j).1⟩,fun j r f hf ν hν => ?_⟩
  have h₀ : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr X.datum.pos.le
  have h := ((hR j).2.caps rfl (X.system j) hν hf).1.weight (-1) E.physical.capChoices.neg_one_mem
    r 0 0 h₀
  refine le_add_self.trans (h.trans_eq (congrArg ENNReal.ofReal ?_))
  rw [pow_zero,Nat.cast_zero,add_zero,mul_one,mul_one]
  rfl

/-- **Lemma** `st:fd147-1:angular` for a prepared prefix. On the branch `u₋` it is a datum of
`st:fm147-2:physical-data` at the numbers `(M,C₀,ϵ)`. -/
def toPhysical : PhysicalData E.physical S η :=
  PhysicalInput.complete ((d.physicalInput hb hM hC hϵ hη hi).tests_of_angular
    (d.physicalBuffer hb hM hC hϵ hη hi) d.angular.chart (d.physicalEstimates hb hM hC hϵ hη hi))

/-- The datum has the same prefix, numbers, adapted frame, chart size and exterior sequence. -/
theorem toPhysical_spec : let Y := d.toPhysical hb hM hC hϵ hη hi
    Y.toSignedPrefix = X ∧ (Y.M = M ∧ Y.C₀ = C₀ ∧ Y.ϵ = ϵ) ∧ HEq Y.frame d.frame ∧
      Y.distortion = d.h ∧ X.ExteriorField E.Ke Y.E :=
  ⟨rfl,⟨rfl,rfl,rfl⟩,HEq.rfl,rfl,d.faces.exterior.choose_spec⟩

end PreparedData

/-! ### The preparation -/

section Preparation

variable {b : PrefixData.CapBounds} {C : Choices p b} {μ : Multipliers C.low} {ε : ℝ}
    {X : Input.{u} C μ ε}

/-- The numbers of the physical input. The signed prefix of the branch `σ` has the size
`η = C₀Mε`, with `C₀,M ≥ 1` and `ε > 0`, and the actual cap size is at most `ε`. -/
theorem PrefixData.Base.Selects.numbers {σ : Sign}
    {Z : SignedPrefix C.signed X.S X.record.q.η} (h : X.Selects σ Z) : Z.branch = σ ∧
      1 ≤ μ.M ∧ 1 ≤ μ.C₀ ∧ 0 < ε ∧ X.record.q.η = μ.C₀ * μ.M * ε ∧
        Z.inputSize = X.record.capSize ∧ Z.inputSize ≤ ε := by
  obtain ⟨Λ,hΛ,L,-,hZ⟩ := h
  obtain ⟨-,⟨-,h₁,-⟩,-,-,-,⟨-,-,h₂⟩,-,h₃,h₄⟩ := X.numbers
  have h₅ : 1 ≤ μ.C₀ := le_trans (by norm_num) ((le_max_left _ _).trans h₃)
  have h₆ : X.record.q.η = μ.C₀ * μ.M * ε := h₁.trans (mul_assoc _ _ _).symm
  have h₇ : 0 < μ.C₀ * μ.M := mul_pos (zero_lt_one.trans_le h₅) (zero_lt_one.trans_le h₄)
  have h₈ : Z.inputSize = X.record.capSize := by
    refine Z.inputSize_spec.2.2.2.symm.trans ?_
    rw [SignedPrefix.signedCap,hZ.cap]
    exact h₂ Z.q
  exact ⟨hZ.branch,h₄,h₅,(pos_iff_pos_of_mul_pos (h₆ ▸ Z.size.1)).mp h₇,h₆,h₈,
    h₈.trans_le (X.initial.1.2.1.trans X.initial.1.2.2.1)⟩

/-- The prepared signed prefixes of the two increasing branches determine a preparation of
`st:zp-s147:prefix-fields`. The physical input is the one of Lemma `st:fd147-1:angular` on the
branch `u₋`, with its prefix, adapted frame, chart size and exterior sequence. -/
def PrefixFields.ofDomain {E : FieldChoices C} {B : ℝ} (hB : E.IsBound B)
    (Z : Sign → SignedPrefix C.signed X.S X.record.q.η) (hZ : ∀ σ, X.Selects σ (Z σ))
    (d : ∀ σ, PreparedData E.prepared (Z σ)) : PrefixFields E X B :=
  have h := (hZ minus).numbers
  { bound := hB
    signed := Z
    selects := hZ
    domain := d
    physical := (d minus).toPhysical h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2
    numbers_eq := ⟨rfl,rfl,rfl⟩
    prefix_eq := rfl
    frame_eq := rfl
    distortion_eq := rfl
    exterior := (d minus).faces.exterior.choose_spec }

/-- A preparation with the bound `B` exists if and only if `B` is a common bound and the signed
prefixes of both increasing branches are prepared. -/
theorem prefixFields_iff {E : FieldChoices C} {B : ℝ} : Nonempty (PrefixFields E X B) ↔
    E.IsBound B ∧ ∀ σ, ∃ Z : SignedPrefix C.signed X.S X.record.q.η,
      X.Selects σ Z ∧ IsPrepared E.prepared Z := by
  refine ⟨fun ⟨F⟩ => ⟨F.bound,fun σ => ⟨F.signed σ,F.selects σ,⟨F.domain σ⟩⟩⟩,fun ⟨hB,H⟩ => ?_⟩
  choose Z hZ d using H
  exact ⟨.ofDomain hB Z hZ fun σ => (d σ).some⟩

/-- One bound for all inputs, conditional on the signed domains. The hypothesis is the conclusion of
Lemma `st:fd147-3:domain` at the parameters `E`, that both branches of every input of size at most
`η₀` have prepared signed prefixes. Then a number `B ≥ 1`, which depends on `E` only and precedes
the multipliers, gives a preparation on every such input. -/
theorem PrefixFields.exists_of_domain {E : FieldChoices C} {η₀ : ℝ}
    (H : ∀ {μ : Multipliers C.low} {ε : ℝ} (X : Input.{u} C μ ε), X.record.q.η ≤ η₀ → ∀ σ,
      ∃ Z : SignedPrefix C.signed X.S X.record.q.η, X.Selects σ Z ∧ IsPrepared E.prepared Z) :
    ∃ B : ℝ, 1 ≤ B ∧ E.IsBound B ∧ ∀ {μ : Multipliers C.low} {ε : ℝ} (X : Input.{u} C μ ε),
      X.record.q.η ≤ η₀ → Nonempty (PrefixFields E X B) := by
  obtain ⟨B,hB⟩ := E.exists_bound
  exact ⟨B,hB.one_le,hB,fun X hX => prefixFields_iff.mpr ⟨hB,H X hX⟩⟩

end Preparation
end Curvature.Aggregation
