import Curvature.LowReference.Choices.Numbers

/-!
# One choice before both signs

Lemma `st:fd180-6:choose`. Every fixed preparation of `st:fd180-6:numbers` and every admissible
Hessian family with two tolerances in the range of `scale:unit` extend to a numerical record with
the same witnesses. The endpoint lemma at `C₀ = max(16,C_prep)` and `K_R` gives `d_lim`, δ, `C_fin`,
`C_wave` and hence M. The elliptic lemma at the given family gives the budget witnesses. Then
`d_* = min(1,d₀,d_bud,d_lim,½log(4/3))`, `C_g` is taken at M, and
`η₀ = min(η_loc(E),η_err/2)`. The numbers `d_buf`, `C_buf` with the initial guarantee exist before
all other choices, and the displayed minima are admissible ceilings.
-/

open Set
noncomputable section

namespace Curvature.NormalRecord

open Initial.Annulus (Parameters)
open LowReference (SliceTolerances)
open LowReference.Selected (BufferNumbers)
open Terminal.ReferenceBuffer (InitialGuarantee)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace UnitPreparation

/-- There are numbers `d_buf`, `C_buf` with the initial guarantee for every common preparation which
contains them. They precede the preparation, the parameters and the extension. -/
theorem exists_buffer : ∃ N : BufferNumbers, ∀ {c : Extension.Classical.Choices}
    {A : Extension.Classical.Setup c} {p : Parameters A} (W : CommonPreparation p),
      W.cap.buffer = N → InitialGuarantee W.cap.input W.cap.buffer := by
  obtain ⟨N,hN⟩ := Terminal.ReferenceBuffer.reference_buffer
  exact ⟨N,fun W hW => hW ▸ hN W.cap.input⟩

/-- The common preparation, the error tolerances and the initial guarantee determine a fixed
preparation, with the displayed minima as ceilings. -/
def standard {W : CommonPreparation p} (hW : W.Admissible.{u}) {T : ErrorTolerances}
    (hT : T.Admissible.{u} W.low W.input) (hI : InitialGuarantee W.cap.input W.cap.buffer) :
    UnitPreparation.{u} p :=
  ⟨W,hW,T,hT,hI,⟨W.capBound,W.opticalBound T.θ⟩,Ceilings.standard hW hT.θ_mem.1⟩

/-- The ceilings can be taken below any prescribed positive numbers. -/
def lower (P : UnitPreparation.{u} p) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    UnitPreparation.{u} p :=
  { P with
    ceilings := ⟨min P.ceilings.θcap a,min P.ceilings.θ₀ b⟩
    bounds := P.bounds.lower ha hb }

end UnitPreparation

/-- **Lemma** `st:fd180-6:choose`. The fixed preparation P, which contains `θ₁₄₇`, `η_err`, `K_R`
with their operator guarantee, extends together with a given admissible Hessian family V and given
tolerances `γ_ℓ`, `β_ℓ` of `scale:unit` to a numerical record with the same witnesses. The final
minimum is `η₀ = min(η_loc(E),η_err/2)`. -/
theorem exists_numerical_record (P : UnitPreparation.{u} p) {V : ℝ → ℝ} {γ β : ℝ}
    (hT : SliceTolerances V γ β) : ∃ R : NumericalRecord P,
      R.budget.family = V ∧ R.budget.γ = γ ∧ R.budget.β = β ∧
        R.η₀ = min (R.scale.ηloc R.E) (P.errors.ηerr/2) := by
  -- item 1
  obtain ⟨e,he⟩ := EndpointWitnesses.exists_admissible.{u} P.choices P.tolerances.one_le
  -- item 2
  obtain ⟨W,hV,hγ,hβ,hW⟩ := BudgetWitnesses.exists_admissible.{u} P.common.low hT
  have hb := hW.positive.2.2.2
  obtain ⟨d,hd,hda,hde⟩ := PrefixParameters.exists_distortion
    (lt_min P.prepared.d₀_pos (lt_min hb.1 he.dlim_pos))
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hda
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂
  have hM := P.le_M e
  let μ : Multipliers P.common.low :=
    ⟨P.C₀,P.M e,d,le_rfl,hM.2.2,⟨hd,h₁.trans P.common.d₀_le.1⟩⟩
  have hP : (⟨P.common,P.errors.θ,P.ceilings,μ⟩ : PrefixParameters p).Admissible.{u} :=
    ⟨P.prepared,P.tolerances.θ_mem.1,P.bounds,h₁,hde⟩
  have hU : (P.scale e W d).Admissible.{u} := hP.unitScale_admissible hW hM.1 h₂
  obtain ⟨Cg,hg⟩ := he.uniform (P.M e) hM.2.2
  -- item 3
  have hE : 0 < P.E e d := lt_min one_pos (lt_min
    (div_pos he.δ_pos (pow_pos (one_pos.trans_le hM.2.2) 4))
    (div_pos hd (mul_pos two_pos (one_pos.trans_le he.one_le_fin))))
  exact ⟨⟨e,he,W,d,hU,h₃,Cg,hg,_,⟨lt_min (hU.ηloc_pos hE) (half_pos P.tolerances.ηerr_mem.1),
    le_rfl⟩⟩,hV,hγ,hβ,rfl⟩

end Curvature.NormalRecord
