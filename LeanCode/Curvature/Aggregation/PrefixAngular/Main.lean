import Curvature.Aggregation.PrefixAngular.Fitted
import Curvature.Aggregation.PrefixAngular.Unique
import Curvature.Optical.Buffer.CapSystems
import Curvature.Optical.MassiveShear.Prefix.Exterior

/-!
# One angular input and restriction of the powers

Lemma `st:fd147-3:angular`. The parameters of `D₀` determine the constant `C_b` and a bound K of the
assembly parameters. For all assembly parameters with this bound and all sufficiently small data of
`D₀` there is one assembly input at the sizes `(C_bη,η,a)`, with `R_* = R`, `ι = χ₀` and `u = u_-`.
The estimates of a record for the powers `{-4,…,3}` and the upper diameter `d_in` contain those for
`{-3,…,3}` and every `d₀ ≤ d_in`, with the same constants, the same split and the same caps,
weights and cells. The continuous shear representatives of all records on one buffer agree at every
point and angle, including the two time faces.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixAngular

open Aggregation.Spectral (Datum)
open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical
open Optical.Buffer (AngularCap AssemblyChoices AssemblyInput CapChoices PreparedBuffer)
open PrefixData
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### The shear representatives at all scales -/

/-- The continuous shear representatives agree at all scales on the buffer B. Two records on B with
any lists, apertures, frequencies and constants have the same fields X and Z of the split and the
same fields `X°` and `Y°`, at every angle and every point of the closed slab. -/
def ShearAgrees {P : Optical.Buffer.Preparation p} {S h η I₀ : ℝ} (B : PreparedBuffer P S h η I₀) :
    Prop :=
  ∀ {F F' : CapChoices} {cs cs' : ℝ} {j j' : ℕ} (K : AngularCap P F S h η I₀ cs j)
    (K' : AngularCap P F' S h η I₀ cs' j'), K.toPreparedBuffer = B → K'.toPreparedBuffer = B →
    ∀ {C C' : ℝ} {U U' : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
      {Z Z' : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ},
      K.toBufferSlab.ShearBounds P.ι U η C Z → K'.toBufferSlab.ShearBounds P.ι U' η C' Z' →
      ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → ∀ θ, (U q θ = U' q θ ∧ Z q θ = Z' q θ) ∧
        K.toBufferSlab.innerShear P.ι U q θ = K'.toBufferSlab.innerShear P.ι U' q θ ∧
        K.toBufferSlab.restShear P.ι U q θ = K'.toBufferSlab.restShear P.ι U' q θ

/-- The representatives agree on every prepared buffer, since the source `F_τ` and the closed area
operator of a section do not depend on the frequency, the caps and the list. -/
theorem shear_agrees {P : Optical.Buffer.Preparation p} {S h η I₀ : ℝ}
    (B : PreparedBuffer P S h η I₀) : ShearAgrees B := by
  intro F F' cs cs' j j' K K' hK hK' C C' U U' Z Z' H H' q hq θ
  subst hK
  have he : K'.toBufferSlab = K.toBufferSlab := congrArg (·.toBufferSlab) hK'
  rw [he] at H' ⊢
  have h₁ : K.toBufferSlab.geometry.Exterior := MassiveShear.Prefix.exterior K.toPreparedBuffer _
  have h₂ : K.toBufferSlab.geometry.Coordinates :=
    MassiveShear.Prefix.coordinates K.toBufferSlab _ K.toPreparedBuffer.charts
  have h₃ := shearSplit_unique h₁ h₂ H.split H'.split hq θ
  refine ⟨h₃,?_,?_⟩
  · rw [Buffer.BufferSlab.innerShear,Buffer.BufferSlab.innerShear,h₃.1]
  · rw [Buffer.BufferSlab.restShear,Buffer.BufferSlab.restShear,h₃.1]

/-! ### Restriction of the powers and the diameter -/

/-- The choices of a record for the list `{-3,…,3}`, the separation threshold `r_*` and the diameter
`d₀` of the cells. -/
def shortChoices (C : IndividualChoices p) {d : ℝ} (hd : d ∈ Ioc (0:ℝ) C.tests.dIn) :
    CapChoices where
  powers := lapseList
  zero_mem := mem_lapseList.mpr ⟨0,by simp,by simp⟩
  neg_one_mem := mem_lapseList.mpr ⟨-1,by simp,by simp⟩
  r := C.r
  one_le_r := C.one_le_r
  d₀ := d
  d₀_mem := ⟨hd.1,hd.2.trans C.tests.dIn_mem.2⟩

/-- The record on the same buffer for the list `{-3,…,3}` and the diameter `d₀`. -/
def shortRecord (C : IndividualChoices p) {d : ℝ} (hd : d ∈ Ioc (0:ℝ) C.tests.dIn)
    {S h η I₀ cs : ℝ} {j : ℕ}
    (K : AngularCap C.assembly.toPreparation (C.tests.capChoices C.one_le_r) S h η I₀ cs j) :
    AngularCap C.assembly.toPreparation (shortChoices C hd) S h η I₀ cs j := relist _ K

/-- **Restriction of a record.** The shear, torsion, symbol, fixed-time and ray estimates for the
list `{-4,…,3}` and the upper diameter `d_in` imply those for `{-3,…,3}` and every `d₀ ≤ d_in` on
the same buffer. The constants and the split are the same. A cap system for the diameter `d₀` is
one for `d_in` with the same centres, weights and cells, and its cap integrals satisfy the
fixed-time and ray estimates with these constants, also with an additional factor `|w|²`. -/
theorem restriction (C : IndividualChoices p) {S h η I₀ cs : ℝ} {j : ℕ}
    {K : AngularCap C.assembly.toPreparation (C.tests.capChoices C.one_le_r) S h η I₀ cs j}
    (H : PrefixData.AngularEstimates C.tests K) {d : ℝ} (hd : d ∈ Ioc (0:ℝ) C.tests.dIn) :
    ((shortRecord C hd K).toPreparedBuffer = K.toPreparedBuffer ∧
      PrefixData.AngularEstimates C.restricted (shortRecord C hd K)) ∧
    ((C.restricted.shear = C.tests.shear ∧ C.restricted.half = C.tests.half ∧
        C.restricted.sym = C.tests.sym ∧ C.restricted.weight = C.tests.weight) ∧
      (C.restricted.fixed = C.tests.fixed ∧ C.restricted.B₀ = C.tests.B₀) ∧
      C.restricted.ray = C.tests.ray ∧ C.restricted.C₁ = C.tests.C₁ ∧
        C.restricted.Kr = C.tests.Kr) ∧
    (∀ U Z, K.toBufferSlab.ShearBounds C.χ₀ U η C.tests.shear Z ↔
      (shortRecord C hd K).toBufferSlab.ShearBounds C.χ₀ U η C.restricted.shear Z) ∧
    ∀ {κ : CapConstants} (_ : κ.c = cs) (hκ : κ.d₀ = d) (s : CapSystem κ j),
      ((s.enlargeCells C.tests.dIn_mem (hκ ▸ hd.2)).Γ = s.Γ ∧
        (s.enlargeCells C.tests.dIn_mem (hκ ▸ hd.2)).η = s.η ∧
        (s.enlargeCells C.tests.dIn_mem (hκ ▸ hd.2)).Ω = s.Ω) ∧
      ∀ ν ∈ s.Γ, ∀ {f : Space → ℂ}, Datum (Spectral.annulus (2^j)) f →
        (shortRecord C hd K).FixedBounds C.tests.fixed C.tests.B₀ ν
          ((shortRecord C hd K).systemFamily s ν f) (s.γ f ν) ∧
        (shortRecord C hd K).SquareBounds C.tests.fixed C.tests.B₀ ν
          ((shortRecord C hd K).systemFamily s ν f) (s.γ f ν) ∧
        (shortRecord C hd K).RayBounds C.tests.ray C.tests.C₁ C.tests.Kr ν
          ((shortRecord C hd K).systemFamily s ν f) (s.γ f ν) := by
  have h₁ : PrefixData.AngularEstimates C.restricted (shortRecord C hd K) :=
    H.restrict rfl (C.powers_eq ▸ Finset.subset_union_left) (shortChoices C hd).zero_mem
      (shortChoices C hd).neg_one_mem rfl
  refine ⟨⟨rfl,h₁⟩,⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,rfl⟩,fun U Z => Iff.rfl,
    fun hc hκ s => ⟨⟨rfl,rfl,rfl⟩,fun ν hν f hf => ?_⟩⟩
  have h₂ := h₁.fixed.caps hc s hν hf
  exact ⟨h₂.1,h₂.2,h₁.rays.caps hc s hν hf⟩

/-! ### The angular input -/

/-- **One angular input.** The number `C_b` is the constant of the optical lemma at a witness of the
angular cap bounds. It and the bound K follow the parameters of `D₀`. Parameters of `D₁` with this
bound exist for all `r_* ≥ 1`, `d_in ∈ (0,1/4]` and shear bounds. For all assembly parameters with
the exterior witnesses and the seed of the prefix and with `I₀,K₀,K_o ≥ K` one has `R_* = R`,
`ι = χ₀` and `C_b ≤ K_o`. Every sufficiently small datum of `D₀` has one assembly input with the cap
size a, the broad size `C_bη ≤ K_oη`, `128C_bη ≤ 1/128` and the upper size η, on the product with
`u = u_-`. The shear representatives agree at all scales on its buffer. -/
theorem angular_input (C : DomainChoices p) : ∃ Cb K : ℝ,
    (1 ≤ Cb ∧ Cb ≤ K ∧ ∃ εA CA, AngularWitness C.low.choices.toPreparation εA CA ∧
      Cb = C.opticalCost CA) ∧
    (∀ {r d b : ℝ}, 1 ≤ r → d ∈ Ioc (0:ℝ) (1/4) → 0 < b → ∃ D : IndividualChoices p,
      D.toDomainChoices = C ∧ K ≤ min D.assembly.I₀ (min D.assembly.K₀ D.assembly.Ko) ∧
        D.r = r ∧ D.tests.dIn = d ∧ D.cShear = b) ∧
    ∀ P : AssemblyChoices p, P.toExteriorChoices = C.ext → P.seed = C.low.choices.seed →
      K ≤ min P.I₀ (min P.K₀ P.Ko) → (P.R = C.R ∧ P.ι = C.χ₀ ∧ Cb ≤ P.Ko) ∧
        C.Small.{u} fun X D =>
          (Cb * X.record.q.η ≤ P.Ko * X.record.q.η ∧ 128 * (Cb * X.record.q.η) ≤ 1/128) ∧
          ∃ I : AssemblyInput P X.S (Cb * X.record.q.η) X.record.q.η X.record.capSize,
            IsAssembled D I ∧ ShearAgrees I.buffer := by
  obtain ⟨⟨h₁,h₂⟩,H⟩ := assemblyBound_spec.{u} C
  obtain ⟨εA,hA⟩ := capWitness_spec C
  refine ⟨broadCost C,assemblyBound.{u} C,⟨h₁,h₂,εA,_,hA,rfl⟩,fun hr hd hb => ?_,
    fun P hP hs hK => ?_⟩
  · obtain ⟨D,rfl,h⟩ := exists_fitted.{u} C hr hd hb
    exact ⟨D,rfl,h⟩
  · obtain ⟨h₃,h₄⟩ := H P hP hs hK
    refine ⟨h₃,small_mono h₄ fun X D ⟨h₅,I,hI⟩ => ⟨⟨?_,h₅⟩,I,hI,shear_agrees _⟩⟩
    exact mul_le_mul_of_nonneg_right h₃.2.2 sizes_eta.1

/-- **The angular records for `D₁`.** For fitted parameters every sufficiently small datum has one
assembly input whose buffer carries, at every frequency `2^j` and at the aperture `c_*` of the caps,
a record with the estimates for `{-4,…,3}` at the upper diameter `d_in`. On the same buffer they
restrict to the list `{-3,…,3}` and the diameter `d₀` of the caps with the same constants and split,
and one pair of continuous shear representatives serves all frequencies. -/
theorem angular_records {C : IndividualChoices p} (hC : Fitted.{u} C) : C.Small.{u} fun X D κ =>
    ∃ I : AssemblyInput C.assembly X.S (broadCost C.toDomainChoices * X.record.q.η) X.record.q.η
        X.record.capSize, IsAssembled D I ∧ ShearAgrees I.buffer ∧ ∀ j : ℕ,
      ∃ K : AngularCap C.assembly.toPreparation (C.tests.capChoices C.one_le_r) X.S
          (broadCost C.toDomainChoices * X.record.q.η) X.record.q.η C.assembly.I₀ κ.caps.c j,
        K.toPreparedBuffer = I.buffer ∧ PrefixData.AngularEstimates C.tests K ∧
          PrefixData.AngularEstimates C.restricted (shortRecord C κ.spec.2.2.1 K) := by
  obtain ⟨η₀,h₀,H⟩ := assembled_records hC
  refine ⟨η₀,h₀,fun X D κ hX => ?_⟩
  obtain ⟨I,hI,h⟩ := H X D κ hX
  refine ⟨I,hI,shear_agrees _,fun j => ?_⟩
  obtain ⟨K,hK,hE⟩ := h j
  exact ⟨K,hK,hE,(restriction C hE κ.spec.2.2.1).1.2⟩

end Curvature.Aggregation.PrefixAngular
