import Curvature.Aggregation.PrefixAngular.Assembly
import Curvature.Aggregation.PrefixData.Angular.Records

/-!
# Fitted parameters of the angular assembly

For `st:fd147-3:angular`. The parameters of `D₀` determine the constant `C_b` of the optical lemma
and a number `K`. All assembly parameters with the exterior witnesses, the seed and the profiles of
the prefix and with `I₀,K₀,K_o ≥ K` give, below one threshold of η, one assembly input at the cap
size `a`, the broad size `C_bη ≤ K_oη` and the upper size η on every datum of `D₀`. The threshold
follows these parameters and precedes the multipliers, the product, the aperture and the partition.
Parameters of `D₁` are fitted if their assembly satisfies this bound. They exist for all `r_*`,
`d_in` and shear bounds, and they supply the records of the angular theorem at every frequency.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical
open Optical.Buffer (AngularCap AssemblyChoices AssemblyInput)
open Optical.InitialCap (physicalCost)
open Optical.NormalData (minus)
open PrefixData
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **One assembly input on every small datum of `D₀`.** The number `K ≥ C_b` follows the parameters
of `D₀` and the witnesses of the angular cap bounds. The assembly parameters P are arbitrary with
the exterior witnesses and the seed of the prefix and with `I₀,K₀,K_o ≥ K`. -/
theorem assembly_input (C : DomainChoices p) {εA CA : ℝ}
    (hA : AngularWitness C.low.choices.toPreparation εA CA) :
    ∃ K : ℝ, C.opticalCost CA ≤ K ∧ ∀ P : AssemblyChoices p, P.toExteriorChoices = C.ext →
      P.seed = C.low.choices.seed → K ≤ min P.I₀ (min P.K₀ P.Ko) →
        (P.R = C.R ∧ P.ι = C.χ₀ ∧ C.opticalCost CA ≤ P.Ko) ∧ C.Small.{u} fun X D =>
          128 * (C.opticalCost CA * X.record.q.η) ≤ 1/128 ∧
          ∃ I : AssemblyInput P X.S (C.opticalCost CA * X.record.q.η) X.record.q.η X.record.capSize,
            IsAssembled D I := by
  obtain ⟨k,Ksh,hb,hc,-,-,H⟩ := broad_original.{u} C hA
  obtain ⟨k',Kf,-,-,-,-,-,hE⟩ := optical_charts.{u} C hA C.low.choices.seed.heat
  have hpos : 0 < C.opticalCost CA := zero_lt_one.trans_le (C.opticalCost_bounds CA).1
  let K₁ := ordinaryBound (atOne k) C.ext.par.Λ
  refine ⟨max (C.opticalCost CA) (max C.seed.C (max (max Ksh C.ext.par.Λ) K₁)),le_max_left _ _,
    fun P hP hs hK => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hK
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂
  have hΛ : P.par.Λ = C.ext.par.Λ := congrArg (·.par.Λ) hP
  have h₄ : C.seed.C ≤ P.I₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h₁
  have h₅ : max Ksh P.par.Λ ≤ P.K₀ := hΛ ▸ ((le_max_left _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans h₂
  have h₆ : ordinaryBound (atOne k) P.par.Λ ≤ P.Ko := hΛ ▸ ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans h₃
  obtain ⟨h₇,h₈⟩ := H P hP hs h₅ h₆
  refine ⟨⟨congrArg (·.R) hP,congrArg (·.ι) hP,h₇⟩,small_mono (small_both h₈ (small_both hE
    (small_both (small_cap C) (small_below C (show 0 < 1 / (128 * 128 * C.opticalCost CA) by
      positivity))))) fun X D ⟨E₁,E₂,⟨t₁,t₂⟩,t₃⟩ => ⟨?_,?_⟩⟩
  · rw [le_div_iff₀ (by positivity)] at t₃
    linarith
  · exact exists_assembled hP hs h₄ E₁ E₂.charts
      ⟨(Domain.size_nonneg (X := X)).trans E₂.size.2,E₂.size.1⟩ t₁ t₂

/-! ### Fitted parameters -/

/-- A witness `C_A` of the angular cap bounds for the preparation of the prefix. -/
def capWitness (C : DomainChoices p) : ℝ :=
  (Strategy.Provisional.exists_angularWitness C.low.choices.toPreparation).choose_spec.choose

theorem capWitness_spec (C : DomainChoices p) :
    ∃ εA, AngularWitness C.low.choices.toPreparation εA (capWitness C) :=
  ⟨_,(Strategy.Provisional.exists_angularWitness
    C.low.choices.toPreparation).choose_spec.choose_spec⟩

/-- The constant `C_b` of the optical lemma at this witness. The broad size is `C_bη`. -/
def broadCost (C : DomainChoices p) : ℝ := C.opticalCost (capWitness C)

/-- The number `K` of the assembly parameters. It follows the parameters of `D₀`. -/
def assemblyBound (C : DomainChoices p) : ℝ :=
  (assembly_input.{u} C (capWitness_spec C).choose_spec).choose

theorem assemblyBound_spec (C : DomainChoices p) : (1 ≤ broadCost C ∧
    broadCost C ≤ assemblyBound.{u} C) ∧ ∀ P : AssemblyChoices p, P.toExteriorChoices = C.ext →
      P.seed = C.low.choices.seed → assemblyBound.{u} C ≤ min P.I₀ (min P.K₀ P.Ko) →
        (P.R = C.R ∧ P.ι = C.χ₀ ∧ broadCost C ≤ P.Ko) ∧ C.Small.{u} fun X D =>
          128 * (broadCost C * X.record.q.η) ≤ 1/128 ∧
          ∃ I : AssemblyInput P X.S (broadCost C * X.record.q.η) X.record.q.η X.record.capSize,
            IsAssembled D I :=
  ⟨⟨(C.opticalCost_bounds _).1,
      (assembly_input.{u} C (capWitness_spec C).choose_spec).choose_spec.1⟩,
    (assembly_input.{u} C (capWitness_spec C).choose_spec).choose_spec.2⟩

/-- The assembly parameters of `D₁` satisfy the bounds `I₀,K₀,K_o ≥ K`. -/
def Fitted (C : IndividualChoices p) : Prop :=
  assemblyBound.{u} C.toDomainChoices ≤ min C.assembly.I₀ (min C.assembly.K₀ C.assembly.Ko)

/-- Fitted parameters exist for all parameters of `D₀`, every `r_* ≥ 1`, every upper diameter
`d_in ∈ (0,1/4]` and every further bound of the aperture. -/
theorem exists_fitted (C : DomainChoices p) {r d b : ℝ} (hr : 1 ≤ r) (hd : d ∈ Ioc (0:ℝ) (1/4))
    (hb : 0 < b) : ∃ D : IndividualChoices p, D.toDomainChoices = C ∧ Fitted.{u} D ∧ D.r = r ∧
      D.tests.dIn = d ∧ D.cShear = b := by
  have h₀ := (assemblyBound_spec.{u} C).1
  have h₁ : 1 ≤ assemblyBound.{u} C := h₀.1.trans h₀.2
  obtain ⟨P,hP,hs,hI,hK,ho,-⟩ := exists_parameters C.toBaseChoices (assemblyBound.{u} C) h₁ h₁
    (physical_allowed C.toBaseChoices) le_rfl
  obtain ⟨D,rfl,rfl,h₂,h₃,h₄⟩ := exists_individualChoices C P hP hs
    (hI.symm ▸ zero_le_one.trans h₁) hr hd hb
  refine ⟨D,rfl,?_,h₂,h₃,h₄⟩
  rw [Fitted,hI,hK,ho,min_self,min_self]

variable {C : IndividualChoices p}

/-- **The records of the angular theorem on the assembly input.** For fitted parameters and all
sufficiently small data of `D₁` there is one assembly input at `(C_bη,η,a)`. Its buffer carries at
every frequency a record with the aperture `c_*` of the caps and the estimates for `{-4,…,3}` at the
upper diameter `d_in`. -/
theorem assembled_records (hC : Fitted.{u} C) : C.Small.{u} fun X D κ =>
    ∃ I : AssemblyInput C.assembly X.S (broadCost C.toDomainChoices * X.record.q.η) X.record.q.η
        X.record.capSize, IsAssembled D I ∧ ∀ j : ℕ,
      ∃ K : AngularCap C.assembly.toPreparation (C.tests.capChoices C.one_le_r) X.S
          (broadCost C.toDomainChoices * X.record.q.η) X.record.q.η C.assembly.I₀ κ.caps.c j,
        K.toPreparedBuffer = I.buffer ∧ AngularEstimates C.tests K := by
  obtain ⟨⟨h₁,-⟩,H⟩ := assemblyBound_spec.{u} C.toDomainChoices
  have hpos : 0 < broadCost C.toDomainChoices := zero_lt_one.trans_le h₁
  obtain ⟨⟨-,-,h₂⟩,h₃⟩ := H C.assembly C.exterior_eq C.seed_eq hC
  refine IndividualChoices.small_of_domain (P := fun X D => _ ∧ _)
    (small_both h₃ (small_below C.toDomainChoices (lt_min C.tests.η_pos
      (div_pos C.tests.h_pos hpos)))) |>.imp fun η₀ h => ⟨h.1,fun X D κ hX => ?_⟩
  obtain ⟨⟨-,I,hI⟩,h₄⟩ := h.2 X D κ hX
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₄
  rw [le_div_iff₀ hpos] at h₆
  have h₇ := (C.witness.records I (le_min (by linarith) (mul_le_mul_of_nonneg_right h₂
    sizes_eta.1)) h₅).2 I.buffer (.inl rfl) κ.caps.c
      ⟨κ.spec.1.1,κ.spec.1.2.1.trans (min_le_left _ _)⟩
  exact ⟨I,hI,h₇⟩

/-- The records of `st:fd147-3:rays` exist for fitted parameters. -/
theorem recorded (hC : Fitted.{u} C) : C.Small.{u} fun X D κ => Recorded X D κ := by
  obtain ⟨η₀,h₀,H⟩ := assembled_records hC
  refine ⟨η₀,h₀,fun X D κ hX => ?_⟩
  obtain ⟨I,hI,h⟩ := H X D κ hX
  refine ⟨broadCost C.toDomainChoices * X.record.q.η,fun j => ?_⟩
  obtain ⟨K,hK,hE⟩ := h j
  exact ⟨K,(congrArg (·.toOpticalSlab) hK).trans hI.slab,hE⟩

end Curvature.Aggregation.PrefixAngular
