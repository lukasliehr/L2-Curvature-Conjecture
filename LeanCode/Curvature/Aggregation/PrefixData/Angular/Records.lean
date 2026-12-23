import Curvature.Aggregation.PrefixData.Individual

/-!
# The angular records of a selected prefix

For `st:fd147-3:rays`. The angular lemma gives, for a datum of `D₁` and its aperture `c_*`, one
record at every frequency `2^j` on the product with the increasing phase `u_-`. The records have the
shear, symbol, fixed-time and ray estimates at the numbers of the angular witnesses. They are the
hypotheses of the individual estimates. The shear split does not depend on the frequency, so one
Borel pair serves all caps.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Chart (Form)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.Buffer (AngularCap BufferSlab)
open Optical.NormalData (Event minus)
open Optical.PhaseSlab (OpticalSlab)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The records of the angular lemma for a datum of `D₁`. At every frequency `2^j` there is a record
with the aperture `c_*` of the caps, the size `η` and the choices of the assembly. Its product and
its phase are those of the datum with `u_-`, and its estimates hold at the numbers of the
witnesses. The chart size `h` is the same at all frequencies. -/
def Recorded {C : IndividualChoices p} {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε) (D : Domain C.toDomainChoices X) (κ : IndividualCaps C) :
    Prop :=
  ∃ h : ℝ, ∀ j : ℕ, ∃ K : AngularCap C.assembly.toPreparation (C.tests.capChoices C.one_le_r)
      X.S h X.record.q.η C.assembly.I₀ κ.caps.c j,
    K.toOpticalSlab = (D.uniform.buffer minus).toOpticalSlab ∧ AngularEstimates C.tests K

section Transfer
variable {S Λ Λ' : ℝ} {B : BufferSlab S Λ} {B' : BufferSlab S Λ'}

/-- Two buffer slabs at the same comparison constant agree if they have the same product and
phase. -/
theorem bufferSlab_ext {B B' : BufferSlab S Λ} (h : B.toOpticalSlab = B'.toOpticalSlab) :
    B = B' := by
  obtain ⟨s,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := B
  obtain ⟨s',h₁',h₂',h₃',h₄',h₅',h₆',h₇'⟩ := B'
  obtain rfl : s = s' := h
  rfl

/-- A statement on a buffer slab passes to every buffer slab with the same product, phase and
comparison constant. -/
theorem bufferSlab_transfer {P : ∀ {Λ : ℝ}, BufferSlab S Λ → Prop} (hΛ : Λ = Λ')
    (h : B.toOpticalSlab = B'.toOpticalSlab) (hB : P B) : P B' := by
  subst hΛ
  exact bufferSlab_ext h ▸ hB

end Transfer

/-! ### Rows on an optical slab -/

/-- The form `(X,Y) ↦ g_t(∇_X N_ω,Y)` of the slice derivative of the normal, extended by zero
on T. -/
def turnForm {S : ℝ} (Q : OpticalSlab S Space) (q : Event) (θ : Sphere) : Form Event :=
  (Q.slab.slice q).bilinearComp
    ((PhaseSlab.covE Q.slab q fun q => PhaseSlab.normal Q.phase q θ).comp
      ((ContinuousLinearMap.inr ℝ ℝ Space).comp (.snd ℝ ℝ Space))) (.snd ℝ ℝ Space)

/-- The rows of the symbol estimates which enter the individual estimates, for the cutoff `χ₀`, the
radius `r₀`, the size η, the constant s of the fields and the constant w of the weights. -/
structure SymbolRows {S : ℝ} (Q : OpticalSlab S Space) (χ₀ : Space → ℝ) (r₀ s w η : ℝ) :
    Prop where
  chi : ∀ (ν θ : Sphere), ∀ r ∈ Ioc 0 r₀, ‖(θ : Space) - ν‖ ≤ r → ∀ v,
    eLpNorm (fun q => PhaseSlab.size Q.slab q (two ((Q.phase.jet q θ).chi -
      (Q.phase.jet q ν).chi))) 2 (PhaseSlab.face Q.phase v θ) ≤ ENNReal.ofReal (s*η*r)
  d : ∀ (ν θ : Sphere), ∀ r ∈ Ioc 0 r₀, ‖(θ : Space) - ν‖ ≤ r → ∀ v,
    eLpNorm (fun q => (Q.phase.jet q θ).d - (Q.phase.jet q ν).d) 2
      (PhaseSlab.face Q.phase v θ) ≤ ENNReal.ofReal (s*η*r)
  normal : ∀ θ, ∀ t ∈ Icc 0 S, ∀ v,
    eLpNorm (fun x => PhaseSlab.size Q.slab (t,x) (two (turnForm Q (t,x) θ))) 2
      (PhaseSlab.sectionArea Q.phase t v θ) ≤ ENNReal.ofReal (s*η)
  weight : ∀ (n : ℕ) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ v,
    eLpNorm (fun x => Q.gradLength (fun q => Q.phase.b q θ ^ (0:ℝ) *
      (χ₀ q.2 * PhaseSlab.tau Q.phase q θ * (Q.phase.b q θ - 1) ^ n)) (t,x)) 2
        (PhaseSlab.sectionArea Q.phase t v θ) ≤ ENNReal.ofReal (w*(η/64^n))

/-- The symbol estimates of a record contain these rows for its product and phase. -/
theorem symbolRows_of_record {P : Optical.Buffer.Preparation p} {F : Buffer.CapChoices}
    {S h η I₀ cs : ℝ} {j : ℕ} {K : AngularCap P F S h η I₀ cs j} {s : ℝ} {W : ℝ → ℝ}
    (E : K.SymbolEstimates s W) (h₀ : (0:ℝ) ∈ F.powers) :
    SymbolRows K.toOpticalSlab P.ι (Buffer.aperture P I₀) s (W 0) η where
  chi ν θ r hr hθ v := by
    refine le_trans ?_ (E.chi_increment ν r hr θ hθ)
    exact (eLpNorm_enorm _).symm.le.trans (le_iSup (fun v => eLpNorm (fun q =>
      ‖PhaseSlab.size K.slab q (two (K.chi q θ - K.chi q ν))‖ₑ) 2
        (PhaseSlab.face K.phase v θ)) v)
  d ν θ r hr hθ v := by
    refine le_trans ?_ (le_self_add.trans (E.d_increment_le ν r hr θ hθ))
    exact (eLpNorm_enorm _).symm.le.trans (le_iSup (fun v => eLpNorm (fun q =>
      ‖K.d q θ - K.d q ν‖ₑ) 2 (PhaseSlab.face K.phase v θ)) v)
  normal θ t ht v := by
    refine le_trans ?_ (E.normal_space θ)
    exact (eLpNorm_enorm _).symm.le.trans (OpticalSlab.section_le_secNorm (Q := K.toOpticalSlab)
      (F := fun q => ‖PhaseSlab.size K.slab q (two (K.normalGrad q θ))‖ₑ) (p := 2) (θ := θ) ht v)
  weight n θ t ht v := by
    refine le_trans ?_ (E.weight_space 0 h₀ n θ)
    exact (eLpNorm_enorm _).symm.le.trans (OpticalSlab.section_le_secNorm (Q := K.toOpticalSlab)
      (F := fun q => ‖K.gradLength (fun q => K.Ga 0 n q θ) q‖ₑ) (p := 2) (θ := θ) ht v)

variable {C : IndividualChoices p} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} {D : Domain C.toDomainChoices X} {κ : IndividualCaps C}

/-- The product of a datum with the increasing phase `u_-`. -/
def Base.opticalSlab {C : BaseChoices p} {μ : Multipliers C.low} (X : Base.{u} C μ ε) :
    OpticalSlab X.S Space := ⟨X.T.pos,X.T.slab,X.phase⟩

/-- The symbol rows hold on the product with `u_-`. -/
theorem Recorded.symbols (R : Recorded X D κ) :
    SymbolRows X.opticalSlab C.χ₀ C.cF C.tests.sym (C.tests.weight 0) X.record.q.η := by
  obtain ⟨h,H⟩ := R
  obtain ⟨K,hK,E⟩ := H 0
  have hι : C.assembly.toPreparation.ι = C.χ₀ := C.assembly_eq.2.1
  have h₁ := symbolRows_of_record E.symbols C.tests.zero_mem
  rw [hK,hι] at h₁
  exact h₁

/-- The comparison constant of the assembly is the one of the prefix. -/
theorem IndividualChoices.ratio_eq (C : IndividualChoices p) :
    C.assembly.toPreparation.par.Λ = Strategy.NormalGraph.prefixConstant 1 := by
  rw [C.assembly_eq.2.2.2.2]
  exact C.par_eq.1.trans C.par_normal.2.1

/-- One shear split serves all caps and frequencies. It has the constant of the witnesses, the
cutoff `χ₀` and the slab of the datum. -/
theorem Recorded.shear (R : Recorded X D κ) : ∃ U W,
    (D.uniform.buffer minus).ShearBounds C.χ₀ U X.record.q.η C.tests.shear W := by
  obtain ⟨h,H⟩ := R
  obtain ⟨K,hK,E⟩ := H 0
  obtain ⟨-,U,W,hU⟩ := E.shear
  have hι : C.assembly.toPreparation.ι = C.χ₀ := C.assembly_eq.2.1
  refine ⟨U,W,?_⟩
  rw [hι] at hU
  exact bufferSlab_transfer (P := fun B => B.ShearBounds C.χ₀ U X.record.q.η C.tests.shear W)
    C.ratio_eq hK hU

end Curvature.Aggregation.PrefixData
