import Curvature.LowReference.Choices.Scales
import Curvature.LowReference.CoreData.Core

/-!
# Uniform error bound on the normal record

Definition `st:fd180-5:signed-tolerances`. For fixed low choices and fixed tolerances `d_low`,
`η_low`, `a_q` the numbers `θ₁₄₇`, `η_err` and `K_R` have the following property. Every normal
record over the low choices which passes the tests has the error record of `st:zp-s147:errors` at
`(K_R,η)`, on its own product, for its original ordered phases and `dV`. The record contains both
weights with one scalar output, the signed sums, the full differential in the observer length and
every birth cut. The numbers precede `C₀`, M, `d_*`, the size, the sign and the product. The domain
includes cap size zero, and `η_err` is compared with `η` only. The normal record contains neither
the optical conclusions of `st:fd180-5:choices` nor a bound for an error operator.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.NormalRecord

open Aggregation.AssembledError (ErrorRecord PhaseProduct)
open Initial.Annulus (Parameters)
open LowReference.CapCore (recordProduct)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The numbers of `st:fd180-5:signed-tolerances`, `θ = θ₁₄₇`, `η_err` and `K = K_R`. -/
structure ErrorTolerances where
  θ : ℝ
  ηerr : ℝ
  K : ℝ

namespace ErrorTolerances

/-- **Definition** `st:fd180-5:signed-tolerances`, for the low choices L and the tolerances
`a_q`, `d_low`, `η_low` of T. -/
structure Admissible (E : ErrorTolerances) (L : Low p) (T : InputTolerances) : Prop where
  θ_mem : E.θ ∈ Ioc (0:ℝ) (1/64)
  ηerr_mem : E.ηerr ∈ Ioc (0:ℝ) (1/64)
  one_le : 1 ≤ E.K
  /-- The error record on every normal record with `d_* ≤ d_low`, `max(η,M²ε) ≤ η_low`, `η ≤ a_q`
  and `η ≤ min(θ₁₄₇,η_err)`. -/
  record : ∀ {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε), μ.d ≤ T.dlow →
    max N.q.η N.q.β ≤ T.ηlow → N.q.η ≤ T.aq → N.q.η ≤ min E.θ E.ηerr →
      ErrorRecord (recordProduct N) E.K N.q.η

/-- The remaining conditions of the text hold for every normal record. One has `0 < d_*`,
`0 < η = C₀Mε`, `β = M²ε`, `C₀ ≥ max(16,C_prep)`, `M ≥ 1` and `C_prep ≥ 2`, and the product of the
error record has the slab and the phases of the normal record. -/
theorem record_values {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε) :
    0 < μ.d ∧ 0 < N.q.η ∧ N.q.η = μ.C₀ * μ.M * ε ∧ N.q.β = μ.M ^ 2 * ε ∧
      max 16 L.Cprep ≤ μ.C₀ ∧ 1 ≤ μ.M ∧ 2 ≤ L.Cprep ∧
        (recordProduct N).slab = N.datum.framed.product ∧ (recordProduct N).u = N.phases.u :=
  ⟨μ.range.1,N.q.m_pos.trans_le N.q.m_le_η,(mul_assoc _ _ _).symm,rfl,μ.lower,μ.one_le_M,
    L.two_le_Cprep,rfl,rfl⟩

/-- An error record is an error record at every larger constant. -/
theorem record_mono {S : ℝ} {P : PhaseProduct S} {K K' η : ℝ} (h : ErrorRecord P K η)
    (hK : K ≤ K') : ErrorRecord P K' η := by
  have h₁ : K * η ≤ K' * η := mul_le_mul_of_nonneg_right hK h.pos.le
  have h₂ : √2 * (K * η) ≤ √2 * (K' * η) := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)
  exact ⟨h.one_le.trans hK,h.pos,
    fun s hs σ f hf => (h.first s hs σ f hf).trans (by gcongr),
    fun s hs σ f hf => (h.second s hs σ f hf).trans (by gcongr),
    fun s hs f hf => (h.first_sum s hs f hf).trans (by gcongr),
    fun s hs f hf => (h.second_sum s hs f hf).trans (by gcongr)⟩

/-- The property passes to smaller positive numbers `θ₁₄₇`, `η_err`, to a larger `K_R` and to
smaller tolerances. -/
theorem Admissible.lower {E E' : ErrorTolerances} {L : Low p} {T T' : InputTolerances}
    (h : E.Admissible.{u} L T) (hθ : E'.θ ∈ Ioc 0 E.θ) (hη : E'.ηerr ∈ Ioc 0 E.ηerr)
    (hK : E.K ≤ E'.K) (h₁ : T'.dlow ≤ T.dlow) (h₂ : T'.ηlow ≤ T.ηlow) (h₃ : T'.aq ≤ T.aq) :
    E'.Admissible.{u} L T' where
  θ_mem := ⟨hθ.1,hθ.2.trans h.θ_mem.2⟩
  ηerr_mem := ⟨hη.1,hη.2.trans h.ηerr_mem.2⟩
  one_le := h.one_le.trans hK
  record N hd hs hq hm := record_mono (h.record N (hd.trans h₁) (hs.trans h₂) (hq.trans h₃)
    (hm.trans (min_le_min hθ.2 hη.2))) hK

end ErrorTolerances

/-- The property applies to every normal record over the choices of `st:fd180-5:choices` at this
`θ₁₄₇` with `max(η,β) ≤ δ_pre` and `η ≤ η_err`. The size `β` is not compared with `η_err`. -/
theorem PrefixParameters.Admissible.error_record {V : PrefixParameters p} (h : V.Admissible.{u})
    {E : ErrorTolerances} (hE : E.Admissible.{u} V.low V.common.input) (hθ : V.θ₁₄₇ ≤ E.θ)
    {ε : ℝ} (N : Record.{u} V.multipliers ε) (hδ : max N.q.η N.q.β ≤ V.δpre)
    (hη : N.q.η ≤ E.ηerr) : ErrorRecord (recordProduct N) E.K N.q.η := by
  have h₀ := (h.tests N.scale rfl hδ).2.2.1
  have h₁ := (le_max_left _ _).trans h₀
  have ho := h.ceilings.optical_le
  exact hE.record N (h.distortion.trans V.common.d₀_le.2.2.1) (h₀.trans ho.2.2.1)
    (h₁.trans ho.2.2.2.1) (le_min ((h₁.trans ho.2.1).trans hθ) hη)

end Curvature.NormalRecord
