import Curvature.LowReference.Choices.SignedTolerances
import Curvature.LowReference.Choices.UnitScale
import Curvature.LowReference.Improvement.Uniform
import Curvature.Terminal.ReferenceBuffer.Result

/-!
# Numerical data for the unit intervals

Definition `st:fd180-6:numbers`. `UnitPreparation` is the fixed preparation: items 1, 2 and 3 of
`st:fd180-5:choices`, the numbers `θ₁₄₇`, `η_err`, `K_R` of `st:fd180-5:signed-tolerances` at
exactly the tolerances `d_low`, `η_low`, `a_q` of item 3, the initial guarantee of
`st:a20-reference-buffer:main` at the very numbers `d_buf`, `C_buf` of this preparation, and the two
ceilings `θ_cap`, `θ₀` of item 5. `NumericalRecord` consists of the successive choices over a fixed
preparation.

1. `C₀ = max(16,C_prep)`, the witnesses `d_lim`, `δ`, `C_fin`, `C_wave` of `st:fd180-2:uniform` at
   `C₀` and `K_R`, and `M = max(4C_buf,2C_fin)`.
2. The choices of `scale:unit` through Δ, L at these `C₀`, M with `d_* ≤ d_lim` and `Δ = δ_pre`, and
   the constant `C_g` of the endpoint estimate at this M.
3. `E = min{1,δ/M⁴,d_*/(2C_fin)}` and `0 < η₀ ≤ min(η_loc(E),η_err/2)`.

All numbers are real and precede the size, the datum, its sign, the endpoint and the higher norms.
-/

open Set
noncomputable section

namespace Curvature.NormalRecord

open Aggregation.AssembledError (ErrorRecord)
open Initial.Annulus (Parameters)
open LowReference.CapCore (recordProduct)
open LowReference.Selected (SignedNumbers)
open Terminal.ReferenceBuffer (InitialGuarantee)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-! ### The fixed preparation -/

/-- **Definition** `st:fd180-6:numbers`, the fixed preparation. -/
structure UnitPreparation (p : Parameters A) where
  /-- Items 1, 2 and 3 of `st:fd180-5:choices`, with `C_prep ≥ max(2,2C_buf)` and `C_I = C_buf`. -/
  common : CommonPreparation p
  prepared : common.Admissible.{u}
  /-- `θ₁₄₇`, `η_err`, `K_R` have the property of `st:fd180-5:signed-tolerances` at these low
  parameters and exactly at the tolerances `d_low`, `η_low`, `a_q` of item 3. -/
  errors : ErrorTolerances
  tolerances : errors.Admissible.{u} common.low common.input
  /-- The very numbers `d_buf`, `C_buf` of the preparation are witnesses of the initial guarantee of
  `st:a20-reference-buffer:main`, for every prepared input, size zero included. -/
  initial : InitialGuarantee common.cap.input common.cap.buffer
  /-- `θ_cap`, `θ₀` of item 5 at this `θ₁₄₇`. They are chosen before the multipliers. -/
  ceilings : Ceilings
  bounds : ceilings.Admissible common errors.θ

/-! ### The witnesses of the endpoint estimate -/

/-- The witnesses `d_lim`, `δ`, `C_fin`, `C_wave` of `st:fd180-2:uniform` and the constant `C_L` of
its leaf estimates. -/
structure EndpointWitnesses where
  dlim : ℝ
  δ : ℝ
  Cfin : ℝ
  Cwave : ℝ
  CL : ℝ

namespace EndpointWitnesses

variable (e : EndpointWitnesses)

/-- `M₀ = 2C_fin`. -/
def M₀ : ℝ := 2 * e.Cfin

/-- The property of the constant `C_g ≥ 1` of `st:fd180-2:uniform` at M: the conclusions of the
lemma for every prefix over the low choices Q with `d_* ≤ d_lim` and `ε ≤ δ/M⁴` that has the error
record at `(K_R,η)`. -/
structure Guarantee (Q : PrefixChoices p) (K_R M Cg : ℝ) : Prop where
  one_le : 1 ≤ Cg
  conclusions : ∀ {d ε : ℝ} (N : Prefix.{u} Q M d ε), d ≤ e.dlim → ε ≤ e.δ/M^4 →
    ErrorRecord (recordProduct N.record) K_R N.record.q.η →
      N.UniformBounds K_R e.CL e.Cfin e.Cwave Cg

/-- The numbers are witnesses of `st:fd180-2:uniform` at the low choices Q and `K_R`, where
`C_R = C₀√2K_R` is `Q.residualCost K_R` and J is `Q.testCost`. They are fixed before M. -/
structure Admissible (Q : PrefixChoices p) (K_R : ℝ) : Prop where
  dlim_pos : 0 < e.dlim
  δ_pos : 0 < e.δ
  one_le_fin : 1 ≤ e.Cfin
  one_le_wave : 1 ≤ e.Cwave
  one_le_leaf : 1 ≤ e.CL
  /-- `δ ≤ min(1/C_L,1/(2C_RJ))`. -/
  δ_le : e.δ ≤ min (1/e.CL) (1/(2*Q.residualCost K_R*Q.testCost))
  uniform : ∀ M : ℝ, 1 ≤ M → ∃ Cg : ℝ, e.Guarantee.{u} Q K_R M Cg

/-- The witnesses exist, by `st:fd180-2:uniform`. -/
theorem exists_admissible (Q : PrefixChoices p) {K_R : ℝ} (hK : 1 ≤ K_R) :
    ∃ e : EndpointWitnesses, e.Admissible.{u} Q K_R := by
  obtain ⟨dlim,δ,Cfin,Cwave,CL,h₁,h₂,h₃,h₄,h₅,h₆,H⟩ := uniform_estimate.{u} Q hK
  refine ⟨⟨dlim,δ,Cfin,Cwave,CL⟩,h₁,h₂,h₃,h₄,h₅,h₆,fun M hM => ?_⟩
  obtain ⟨Cg,h,hg⟩ := H hM
  exact ⟨Cg,h,fun N => hg N⟩

end EndpointWitnesses

/-! ### The numbers determined by the choices -/

namespace UnitPreparation

variable (P : UnitPreparation.{u} p) (e : EndpointWitnesses)

/-- `C₀ = max(16,C_prep)`. -/
def C₀ : ℝ := max 16 P.common.low.Cprep

/-- The low parameters of `st:fd180-2:prefix` with this `C₀` and the cap threshold `θ_cap`. -/
def choices : PrefixChoices p := ⟨P.common.low,P.bounds.wave P.prepared,P.C₀,le_rfl⟩

/-- `M = max(4C_buf,M₀)` with `M₀ = 2C_fin`. -/
def M : ℝ := max (4 * P.common.cap.buffer.Cbuf) e.M₀

/-- The scales of `scale:unit` at these `C₀`, M on the same low parameters and cap, with `C_L` of
item 1, `d₀` of item 4 and `θ_cap` of item 5 of `st:fd180-5:choices` and with `Δ = δ_pre`. -/
def scale (W : BudgetWitnesses) (d : ℝ) : UnitScale p :=
  ⟨⟨P.choices,P.common.cap.thresholds,P.common.cap.buffer,P.M e,P.common.d₀⟩,W,d,
    P.common.δpre P.ceilings P.C₀⟩

/-- `E = min{1,δ/M⁴,d_*/(2C_fin)}`. -/
def E (d : ℝ) : ℝ := min 1 (min (e.δ / P.M e ^ 4) (d / (2 * e.Cfin)))

theorem le_M : 4 * P.common.cap.buffer.Cbuf ≤ P.M e ∧ 2 * e.Cfin ≤ P.M e ∧ 1 ≤ P.M e := by
  have h : 4 * P.common.cap.buffer.Cbuf ≤ P.M e := le_max_left _ _
  exact ⟨h,le_max_right _ _,by linarith [P.common.cap.buffer.one_le]⟩

end UnitPreparation

/-! ### The numerical record -/

/-- **Definition** `st:fd180-6:numbers`. A numerical record over a fixed preparation P, the
successive choices with the uniform implications of the supplier constants. The numbers
`C₀ = max(16,C_prep)`, `M = max(4C_buf,2C_fin)`, `Δ = δ_pre` and E are determined by the choices. -/
structure NumericalRecord (P : UnitPreparation.{u} p) where
  /-- Item 1. `d_imp = d_lim`, `δ`, `C_fin`, `C_wave` of `st:fd180-2:uniform` at `C₀` and `K_R`. -/
  endpoint : EndpointWitnesses
  witnesses : endpoint.Admissible.{u} P.choices P.errors.K
  /-- Item 2. The Hessian family, the tolerances and the other budget witnesses of `scale:unit`. -/
  budget : BudgetWitnesses
  /-- `d_*`. -/
  d : ℝ
  /-- The conditions of `scale:unit` through `Δ = δ_pre` and L. -/
  scaled : (P.scale endpoint budget d).Admissible.{u}
  /-- `d_* ≤ d_imp`. -/
  distortion : d ≤ endpoint.dlim
  /-- `C_g` of the same endpoint estimate at this M. -/
  Cg : ℝ
  improved : endpoint.Guarantee.{u} P.choices P.errors.K (P.M endpoint) Cg
  /-- Item 3. `0 < η₀ ≤ min(η_loc(E),η_err/2)`. -/
  η₀ : ℝ
  range : η₀ ∈ Ioc 0 (min ((P.scale endpoint budget d).ηloc (P.E endpoint d)) (P.errors.ηerr/2))

namespace NumericalRecord

variable {P : UnitPreparation.{u} p} (R : NumericalRecord P)

/-- `M = max(4C_buf,2C_fin)`. -/
abbrev M : ℝ := P.M R.endpoint

/-- `E = min{1,δ/M⁴,d_*/(2C_fin)}`. -/
abbrev E : ℝ := P.E R.endpoint R.d

/-- The scales of `scale:unit`. They contain `Δ = δ_pre` and L. -/
abbrev scale : UnitScale p := P.scale R.endpoint R.budget R.d

/-- The multipliers `C₀`, M, `d_*`. -/
def multipliers : Multipliers P.common.low :=
  ⟨P.C₀,R.M,R.d,le_rfl,(P.le_M _).2.2,⟨R.scaled.distortion.1,R.scaled.d_le.1⟩⟩

/-- The choices of `st:fd180-5:choices` with these multipliers. -/
def parameters : PrefixParameters p := ⟨P.common,P.errors.θ,P.ceilings,R.multipliers⟩

/-- These choices satisfy all conditions of `st:fd180-5:choices`. -/
theorem admissible : R.parameters.Admissible.{u} where
  common := P.prepared
  θ_pos := P.tolerances.θ_mem.1
  ceilings := P.bounds
  distortion := R.scaled.d_le.2.1
  tolerance := R.scaled.tolerance

/-- The low parameters of the prefix, the scales and their first parameters are the ones over these
choices. In particular the prepared input, `C₀`, M, `d_*`, `d₀` and `Δ = δ_pre` agree. -/
theorem parameters_eq : R.admissible.prefixChoices = P.choices ∧
    R.admissible.unitScale R.budget = R.scale ∧ R.scale.base.input = P.common.cap.input ∧
    R.scale.base.buffer = P.common.cap.buffer ∧ R.scale.base.choices.C₀ = P.C₀ ∧
    R.scale.base.M = R.M ∧ R.scale.d = R.d ∧ R.scale.Δ = R.parameters.δpre ∧
    R.scale.base.d₀ = P.common.d₀ ∧ R.scale.base.choices.wave.θ = P.ceilings.θcap ∧
    R.scale.base.cu = 1/(P.common.low.Cprep*P.C₀*R.M) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- `d_*` is within the geometric tolerance `d₀`, the intrinsic tolerance `d_imp` of the endpoint
estimate and the budget tolerance `d_bud`, and `128C_ray Δ ≤ 1/128`. -/
theorem distortion_le : 0 < R.d ∧ R.d ≤ 1 ∧ R.d ≤ P.common.d₀ ∧ R.d ≤ R.endpoint.dlim ∧
    R.d ≤ R.budget.dbud ∧ Real.exp (2 * R.d) ≤ 4/3 ∧
    128 * P.common.Cray * R.scale.Δ ≤ 1/128 := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp R.scaled.distortion.2
  exact ⟨R.scaled.distortion.1,h₁,(le_min_iff.mp h₂).1,R.distortion,(le_min_iff.mp h₂).2,
    R.scaled.tolerance,P.common.ray_δpre P.ceilings P.C₀⟩

/-- `0 < E ≤ 1`, `E ≤ δ/M⁴` and `E ≤ d_*/(2C_fin)`. -/
theorem E_le : 0 < R.E ∧ R.E ≤ 1 ∧ R.E ≤ R.endpoint.δ / R.M ^ 4 ∧
    R.E ≤ R.d / (2 * R.endpoint.Cfin) := by
  have hM : 0 < R.M := one_pos.trans_le (P.le_M R.endpoint).2.2
  have hC : 0 < R.endpoint.Cfin := one_pos.trans_le R.witnesses.one_le_fin
  have h : R.E ≤ 1 ∧ R.E ≤ R.endpoint.δ / R.M ^ 4 ∧ R.E ≤ R.d / (2 * R.endpoint.Cfin) := by
    simpa only [UnitPreparation.E,le_min_iff] using le_refl R.E
  exact ⟨lt_min one_pos (lt_min (div_pos R.witnesses.δ_pos (pow_pos hM 4))
    (div_pos R.scaled.distortion.1 (mul_pos two_pos hC))),h⟩

/-- The short-wave ceilings `E ≤ 1/(C_LM)` and `E ≤ 1/(2C_RMJ)`, by the two bounds on δ and
`M⁴ ≥ M > 0`. -/
theorem short_wave : R.E ≤ 1/(R.endpoint.CL*R.M) ∧
    R.E ≤ 1/(2*P.choices.residualCost P.errors.K*R.M*P.choices.testCost) := by
  have hM := (P.le_M R.endpoint).2.2
  have hM₀ : 0 < R.M := one_pos.trans_le hM
  have h₁ : R.E ≤ R.endpoint.δ / R.M := R.E_le.2.2.1.trans
    (div_le_div_of_nonneg_left R.witnesses.δ_pos.le hM₀ (le_self_pow₀ hM (by norm_num)))
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp R.witnesses.δ_le
  constructor
  · refine h₁.trans ((div_le_div_of_nonneg_right h₂ hM₀.le).trans_eq ?_)
    rw [div_div]
  · refine h₁.trans ((div_le_div_of_nonneg_right h₃ hM₀.le).trans_eq ?_)
    rw [div_div]
    congr 1
    ring

/-- The last choices E and `η₀` satisfy the conditions of `scale:unit`, and `η₀ ≤ η_err/2 < 1`. -/
theorem size : R.scale.Size R.E R.η₀ ∧ R.η₀ ≤ P.errors.ηerr/2 ∧ R.η₀ ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp R.range.2
  exact ⟨⟨R.E_le.1,R.range.1,h₁⟩,h₂,R.range.1,
    h₂.trans (by linarith [P.tolerances.ηerr_mem.2])⟩

/-- The numbers of `st:fd180-6:datum` of the record. -/
def signedNumbers : SignedNumbers := R.admissible.signedNumbers R.size.2.2

theorem signedNumbers_eq : R.signedNumbers.buffer = P.common.cap.buffer ∧
    R.signedNumbers.Cprep = P.common.low.Cprep ∧ R.signedNumbers.C₀ = P.C₀ ∧
    R.signedNumbers.M = R.M ∧ R.signedNumbers.d = R.d ∧ R.signedNumbers.η₀ = R.η₀ ∧
    R.signedNumbers.cu = R.scale.base.cu := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end NumericalRecord
end Curvature.NormalRecord
